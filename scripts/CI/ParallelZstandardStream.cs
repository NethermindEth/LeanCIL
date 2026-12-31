using System.Buffers;
using System.IO.Compression;

/// <summary>
/// Compresses what is written into consecutive Zstandard frames, several at a time. A decoder reads the
/// frames as one stream, and each frame ends with a checksum of its contents.
/// </summary>
internal sealed class ParallelZstandardStream : Stream
{
    /// <summary>A frame cannot refer to an earlier one, so small frames make a larger archive.</summary>
    const int DefaultFrameBytes = 16 << 20;
    const int CompressionLevel = 3;
    /// <summary>Each worker holds two buffers of a frame's size. More workers wait for the tar stream.</summary>
    const int MaximumWorkers = 8;

    readonly Stream output;
    readonly int workers;
    readonly int frameBytes;
    readonly Queue<Frame> compressing = new();
    Frame filling;
    bool disposed;

    /// <summary>Writes to <paramref name="output"/> and leaves it open.</summary>
    internal ParallelZstandardStream(Stream output)
        : this(output, Math.Min(Environment.ProcessorCount, MaximumWorkers), DefaultFrameBytes) { }

    internal ParallelZstandardStream(Stream output, int workers, int frameBytes)
    {
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(workers);
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(frameBytes);
        this.output = output;
        this.workers = workers;
        this.frameBytes = frameBytes;
        filling = new Frame(frameBytes);
    }

    /// <summary>The contents of one frame and room for its compressed form, reused once it is written.</summary>
    sealed class Frame(int capacity)
    {
        readonly byte[] contents = GC.AllocateUninitializedArray<byte>(capacity);
        readonly byte[] compressed = GC.AllocateUninitializedArray<byte>(
            checked((int)ZstandardEncoder.GetMaxCompressedLength(capacity)));
        int length;
        Task<int>? compression;

        internal bool IsEmpty => length == 0;
        internal bool IsFull => length == contents.Length;

        /// <summary>Takes the start of <paramref name="data"/> that fits and returns the rest.</summary>
        internal ReadOnlySpan<byte> Fill(ReadOnlySpan<byte> data)
        {
            var taken = Math.Min(data.Length, contents.Length - length);
            data[..taken].CopyTo(contents.AsSpan(length));
            length += taken;
            return data[taken..];
        }

        internal void StartCompression() => compression = Task.Run(Compress);

        int Compress()
        {
            using var encoder = new ZstandardEncoder(
                new ZstandardCompressionOptions { Quality = CompressionLevel, AppendChecksum = true });
            var status = encoder.Compress(contents.AsSpan(0, length), compressed, out var consumed,
                out var written, isFinalBlock: true);
            if (status != OperationStatus.Done || consumed != length)
                throw new InvalidDataException("Incomplete Zstandard frame: " + status);
            return written;
        }

        /// <summary>Waits for the compressed frame, writes it and empties this one.</summary>
        internal void WriteTo(Stream output)
        {
            output.Write(compressed, 0, compression!.GetAwaiter().GetResult());
            length = 0;
        }
    }

    public override void Write(ReadOnlySpan<byte> buffer)
    {
        ObjectDisposedException.ThrowIf(disposed, this);
        while (!buffer.IsEmpty)
        {
            buffer = filling.Fill(buffer);
            if (!filling.IsFull) continue;
            StartCompression();
            filling = compressing.Count < workers ? new Frame(frameBytes) : WriteOldest();
        }
    }

    public override void Write(byte[] buffer, int offset, int count) => Write(buffer.AsSpan(offset, count));

    void StartCompression()
    {
        filling.StartCompression();
        compressing.Enqueue(filling);
    }

    /// <summary>Frames leave in the order they were filled.</summary>
    Frame WriteOldest()
    {
        var frame = compressing.Dequeue();
        frame.WriteTo(output);
        return frame;
    }

    /// <summary>Writes the last frame, which holds the end of the stream.</summary>
    protected override void Dispose(bool disposing)
    {
        if (disposing && !disposed)
        {
            disposed = true;
            if (!filling.IsEmpty) StartCompression();
            while (compressing.Count > 0) WriteOldest();
        }
        base.Dispose(disposing);
    }

    /// <summary>Does nothing: a partly filled frame is written only on disposal.</summary>
    public override void Flush() { }

    public override bool CanRead => false;
    public override bool CanSeek => false;
    public override bool CanWrite => !disposed;
    public override long Length => throw new NotSupportedException();

    public override long Position
    {
        get => throw new NotSupportedException();
        set => throw new NotSupportedException();
    }

    public override int Read(byte[] buffer, int offset, int count) => throw new NotSupportedException();
    public override long Seek(long offset, SeekOrigin origin) => throw new NotSupportedException();
    public override void SetLength(long value) => throw new NotSupportedException();
}
