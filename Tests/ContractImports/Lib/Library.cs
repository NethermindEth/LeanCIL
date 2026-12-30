namespace ImportFixture;

public class Library
{
    public static ulong AddOne(ulong value) => value + 1;
    public static ulong Twice(ulong value) => value * 2;
    public static ulong Twice<T>(ulong value) => value * 2;
    public static T Identity<T>(T value) => value;
}
