namespace InterfaceFixture;

/// <summary>A set of limits whose implementations the caller's extraction never sees.</summary>
public interface ILimits
{
    bool IsEnabled { get; }
    int MaxSize { get; }
    int Scale(int value, long factor);
    long Unstated();
}
