using System.Buffers.Binary;
using System.Globalization;
using System.Numerics;
using System.Security.Cryptography;
using System.Text;

/// <summary>
/// Lean source for an assembly file as a `StrictBinding.ImageBytes` constant, and for the SHA-256
/// proof of that constant as separate per-page lemmas, so no single kernel evaluation holds more
/// than one page of hashing. The generated text is never trusted: the kernel rejects a page lemma
/// or an image whose digest is not the stated one.
/// </summary>
static class BindingImage
{
    const int ChunkBytes = 64;
    const int PageChunks = 64;
    const int PageBytes = ChunkBytes * PageChunks;

    static readonly uint[] InitialState =
        [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

    static readonly uint[] RoundConstants =
    [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
    ];

    /// <summary>The lowercase hexadecimal SHA-256 digest of a file.</summary>
    internal static string Digest(byte[] file) => Convert.ToHexStringLower(SHA256.HashData(file));

    /// <summary>A page stays packed until a read or a digest proof needs one of its chunks.</summary>
    internal static string Definitions(byte[] file)
    {
        var text = new StringBuilder();
        for (var page = 0; page < PageCount(file.Length); page++)
        {
            var first = page * PageBytes;
            var present = Math.Min(file.Length - first, PageBytes);
            var chunks = (present + ChunkBytes - 1) / ChunkBytes;
            var bytes = file.AsSpan(first, present);
            if (present % ChunkBytes != 0)
            {
                bytes = new byte[chunks * ChunkBytes];
                file.AsSpan(first, present).CopyTo(bytes);
            }
            text.Append(CultureInfo.InvariantCulture, $"def page{page} : StrictBinding.ImagePage := ⟨{chunks}, ");
            NumeralCode.Append(text, bytes);
            text.Append("⟩\n\n");
        }
        return text.Append(ImageDefinition(file.Length)).ToString();
    }

    /// <summary>The page suffixes let the kernel check each hash step with one page of lookahead.</summary>
    internal static string ImageDefinition(int length)
    {
        var pages = PageCount(length);
        var text = new StringBuilder($"def pages{pages} : List StrictBinding.ImagePage := []\n");
        for (var page = pages - 1; page >= 0; page--)
        {
            text.Append($"def pages{page} : List StrictBinding.ImagePage := page{page} :: pages{page + 1}\n");
        }
        return text.Append($"def image : StrictBinding.ImageBytes := ⟨{length}, pages0⟩\n").ToString();
    }

    /// <summary>
    /// The digest theorem proved by one kernel evaluation: only for files of a few kilobytes, since
    /// the kernel keeps every intermediate term of the evaluation.
    /// </summary>
    internal static string SingleDigestTheorem(byte[] file) => file.Length > PageBytes
        ? throw new ArgumentException(
            "A single kernel evaluation is only for one page of file; use the paged theorem.")
        : $"theorem digest : StrictBinding.DigestIs image\n    0x{Digest(file)} := by decide +kernel\n";

    /// <summary>
    /// Each page lemma checks the hash state it leaves and each suffix composes one lemma with the next suffix.
    /// Callers that skip compile-time kernel checking must replay the module.
    /// </summary>
    internal static string PagedDigestTheorem(byte[] file, bool skipCompileCheck)
    {
        var pages = PageCount(file.Length);
        if (pages == 0)
        {
            return SingleDigestTheorem(file);
        }
        var states = PageStates(file, pages);
        string State(int page) => page == 0 ? "StrictBinding.Sha256.initialState" : Words(states[page]);
        string Plan(int page) => $"(StrictBinding.Sha256.hashPlan pages{page} {file.Length})";

        var text = new StringBuilder();
        var skip = skipCompileCheck ? "set_option debug.skipKernelTC true in\n" : "";
        for (var page = 0; page < pages; page++)
        {
            text.Append($"{skip}theorem hash{page} : StrictBinding.Sha256.hashBlocks {State(page)} " +
                $"{PageTerm(page, pages, file.Length)} = {State(page + 1)} :=\n" +
                "  StrictBinding.Sha256.hashBlocks_of_evaluated (by decide +kernel)\n");
        }
        var final = State(pages);
        for (var page = pages - 1; page >= 0; page--)
        {
            var tail = page + 1 == pages ? "(.nil _)" : $"tail{page + 1}";
            text.Append($"theorem tail{page} : StrictBinding.Sha256.PagesHash {State(page)} {Plan(page)} " +
                $"{final} := .cons hash{page} {tail}\n");
        }
        text.Append($"theorem digest : StrictBinding.DigestIs image 0x{Digest(file)} :=\n");
        text.Append($"  StrictBinding.digestIs_of_hashes (final := {final}) (blocks := {Plan(0)})\n");
        text.Append("    rfl tail0 (by decide +kernel) (by decide +kernel)\n");
        return text.ToString();
    }

    static int PageCount(int length) => (length + PageBytes - 1) / PageBytes;

    /// <summary>Only the last page includes the final padding blocks.</summary>
    static string PageTerm(int page, int pages, int length) =>
        page + 1 < pages ? $"page{page}.chunks" : $"(CIL.Crypto.padded page{page}.chunks {length})";

    static string Words(uint[] state) => "[" + string.Join(", ", state.Select(word => $"0x{word:x8}")) + "]";

    /// <summary>The hash state before page k, for k up to the page count: the state after the last page.</summary>
    static uint[][] PageStates(byte[] file, int pages)
    {
        var wholeChunks = file.Length / ChunkBytes * ChunkBytes;
        var rest = file.AsSpan(wholeChunks);
        const int markerAndLength = 1 + sizeof(ulong);
        var padded = new byte[rest.Length + markerAndLength <= ChunkBytes ? ChunkBytes : 2 * ChunkBytes];
        rest.CopyTo(padded);
        padded[rest.Length] = 0x80;
        BinaryPrimitives.WriteUInt64BigEndian(padded.AsSpan(padded.Length - sizeof(ulong)), (ulong)file.Length * 8);
        var states = new uint[pages + 1][];
        var schedule = new uint[64];
        uint[] state = [.. InitialState];
        states[0] = InitialState;
        void Hash(ReadOnlySpan<byte> chunks)
        {
            for (; !chunks.IsEmpty; chunks = chunks[ChunkBytes..]) Compress(state, schedule, chunks[..ChunkBytes]);
        }
        for (var page = 0; page < pages; page++)
        {
            var first = page * PageBytes;
            Hash(file.AsSpan(first, Math.Min(wholeChunks - first, PageBytes)));
            if (page + 1 == pages) Hash(padded);
            states[page + 1] = [.. state];
        }
        var final = new byte[32];
        for (var index = 0; index < 8; index++)
            BinaryPrimitives.WriteUInt32BigEndian(final.AsSpan(4 * index), state[index]);
        if (Convert.ToHexStringLower(final) != Digest(file))
            throw new InvalidOperationException("SHA-256 midstates disagree with the file digest");
        return states;
    }

    static uint Rotate(uint word, int amount) => BitOperations.RotateRight(word, amount);

    /// <summary>Advances the state by one block. Every word of the schedule is overwritten before it is read.</summary>
    static void Compress(uint[] state, uint[] schedule, ReadOnlySpan<byte> block)
    {
        for (var index = 0; index < 16; index++)
            schedule[index] = BinaryPrimitives.ReadUInt32BigEndian(block[(4 * index)..]);
        for (var index = 16; index < 64; index++)
        {
            var near = schedule[index - 15];
            var far = schedule[index - 2];
            var low = Rotate(near, 7) ^ Rotate(near, 18) ^ (near >> 3);
            var high = Rotate(far, 17) ^ Rotate(far, 19) ^ (far >> 10);
            schedule[index] = schedule[index - 16] + low + schedule[index - 7] + high;
        }
        var (a, b, c, d, e, f, g, h) =
            (state[0], state[1], state[2], state[3], state[4], state[5], state[6], state[7]);
        for (var index = 0; index < 64; index++)
        {
            var upperE = Rotate(e, 6) ^ Rotate(e, 11) ^ Rotate(e, 25);
            var first = h + upperE + ((e & f) ^ (~e & g)) + RoundConstants[index] + schedule[index];
            var upperA = Rotate(a, 2) ^ Rotate(a, 13) ^ Rotate(a, 22);
            var second = upperA + ((a & b) ^ (a & c) ^ (b & c));
            (h, g, f, e, d, c, b, a) = (g, f, e, d + first, c, b, a, first + second);
        }
        state[0] += a;
        state[1] += b;
        state[2] += c;
        state[3] += d;
        state[4] += e;
        state[5] += f;
        state[6] += g;
        state[7] += h;
    }
}

/// <summary>
/// Lean source for bytes as one big-endian number: one hexadecimal numeral of at most
/// <see cref="LiteralBytes"/> bytes, or the codes of its first half of numerals and of the rest joined by
/// <c>Nat.lor</c> and <c>Nat.shiftLeft</c>. One joined term keeps numerals with equal low bytes from colliding in
/// the kernel's caches, which hash a numeral by its low 64 bits.
/// </summary>
static class NumeralCode
{
    /// <summary>
    /// The most bytes one numeral holds: the elaborator parses a numeral in time quadratic in its digits.
    /// </summary>
    internal const int LiteralBytes = 256;

    /// <summary>Appends the code of <paramref name="data"/>.</summary>
    internal static void Append(StringBuilder text, ReadOnlySpan<byte> data) =>
        Append(text, data, new char[2 * Math.Min(data.Length, LiteralBytes)]);

    static void Append(StringBuilder text, ReadOnlySpan<byte> data, char[] digits)
    {
        if (data.Length <= LiteralBytes)
        {
            Convert.TryToHexString(data, digits, out var written);
            text.Append("0x").Append(digits, 0, written);
            return;
        }
        var highBytes = (data.Length + LiteralBytes - 1) / LiteralBytes / 2 * LiteralBytes;
        text.Append("(Nat.lor (Nat.shiftLeft ");
        Append(text, data[..highBytes], digits);
        text.Append(CultureInfo.InvariantCulture, $" {8 * (data.Length - highBytes)}) ");
        Append(text, data[highBytes..], digits);
        text.Append(')');
    }
}
