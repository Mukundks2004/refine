using System.Numerics;
using System.Text;

namespace Refine.Translator;

internal sealed class WasmReader(byte[] bytes)
{
    private int position;
    public bool AtEnd => position == bytes.Length;
    public int Remaining => bytes.Length - position;

    public byte ReadByte()
    {
        if (AtEnd) throw new TranslationException("unexpected end of Wasm");
        return bytes[position++];
    }

    public byte[] ReadBytes(uint count)
    {
        if (count > bytes.Length - position)
            throw new TranslationException("section extends past end of Wasm");
        byte[] result = bytes.AsSpan(position, (int)count).ToArray();
        position += (int)count;
        return result;
    }

    public uint ReadU32()
    {
        ulong value = 0;
        for (int i = 0; i < 5; i++)
        {
            byte b = ReadByte();
            value |= (ulong)(b & 0x7f) << (7 * i);
            if ((b & 0x80) == 0)
            {
                if (value > uint.MaxValue)
                    throw new TranslationException("integer exceeds Wasm encoding width");
                return (uint)value;
            }
        }
        throw new TranslationException("invalid unsigned LEB128");
    }

    public BigInteger ReadSigned(int bits)
    {
        BigInteger value = 0;
        int shift = 0;
        for (int i = 0; i < (bits + 6) / 7; i++)
        {
            byte b = ReadByte();
            value |= (BigInteger)(b & 0x7f) << shift;
            shift += 7;
            if ((b & 0x80) == 0)
            {
                if ((b & 0x40) != 0) value -= BigInteger.One << shift;
                BigInteger limit = BigInteger.One << (bits - 1);
                if (value < -limit || value >= limit)
                    throw new TranslationException("integer exceeds Wasm encoding width");
                return value;
            }
        }
        throw new TranslationException("invalid signed LEB128");
    }

    public string ReadName()
    {
        try { return new UTF8Encoding(false, true).GetString(ReadBytes(ReadU32())); }
        catch (DecoderFallbackException) { throw new TranslationException("invalid UTF-8 name"); }
    }

    public void Finish()
    {
        if (!AtEnd) throw new TranslationException("unexpected trailing bytes");
    }
}
