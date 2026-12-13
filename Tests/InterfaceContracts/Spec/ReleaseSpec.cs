namespace InterfaceFixture;

/// <summary>A release specification whose implementations the caller's extraction never sees.</summary>
public interface IReleaseSpec
{
    bool IsEip155Enabled { get; }
    int MaxCodeSize { get; }
    long Unstated();
}
