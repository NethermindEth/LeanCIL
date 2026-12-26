using System.Runtime.CompilerServices;

namespace Examples;

/// <summary>Twenty bytes stored inline.</summary>
[InlineArray(20)]
public struct Bytes20
{
    private byte _element0;
}

/// <summary>Four 64-bit words stored inline.</summary>
[InlineArray(4)]
public struct Words4
{
    private ulong _element0;
}

/// <summary>
/// Inline array structs, which CoreCLR sizes as their one field repeated the declared number of times.
/// </summary>
public static class InlineArrays
{
    /// <summary>Writes the first and last bytes and reads them back with an untouched one.</summary>
    public static byte Ends(byte value)
    {
        Bytes20 bytes = default;
        bytes[3] = value;
        bytes[19] = (byte)(value + 1);
        return (byte)(bytes[3] + bytes[19] + bytes[0]);
    }

    /// <summary>Copies a word array and reads the copy.</summary>
    public static ulong Copied(ulong value)
    {
        Words4 words = default;
        words[1] = value;
        words[3] = ~value;
        Words4 copy = words;
        return copy[1] ^ copy[3] ^ copy[0];
    }

    /// <summary>The size of the word array.</summary>
    public static int WordsSize() => Unsafe.SizeOf<Words4>();

    /// <summary>Reads the byte at a variable index, which the indexer checks.</summary>
    public static byte At(byte value, int index)
    {
        Bytes20 bytes = default;
        bytes[5] = value;
        return bytes[index];
    }
}
