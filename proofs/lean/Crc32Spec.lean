/-!
# What a CRC-32 is

The checksum of gzip, PNG and zip (RFC 1952, section 8), written the slow and obvious way: one bit
at a time, with no tables. This is what the proof says Blood's fast code computes, so it is part of
what the proof trusts. It is short on purpose.
-/
namespace Crc32

/-- One step of the division, on one bit: shift right, and subtract the polynomial (`0xEDB88320`,
bits reversed) when the bit that falls out is set. -/
def bitStep (c : BitVec 32) : BitVec 32 :=
  if c.getLsbD 0 then (c >>> 1) ^^^ 0xEDB88320#32 else c >>> 1

/-- Eight bit steps. -/
def zeroByte (c : BitVec 32) : BitVec 32 :=
  bitStep (bitStep (bitStep (bitStep (bitStep (bitStep (bitStep (bitStep c)))))))

/-- Takes in one byte of data. -/
def byteStep (c : BitVec 32) (b : BitVec 8) : BitVec 32 := zeroByte (c ^^^ b.setWidth 32)

/-- Continues the CRC-32 `crc` over more `data`. -/
def update (crc : BitVec 32) (data : List (BitVec 8)) : BitVec 32 := ~~~ (data.foldl byteStep (~~~ crc))

/-- The CRC-32 of `data`. -/
def crc32 (data : List (BitVec 8)) : BitVec 32 := update 0#32 data

/-- The published check value: the CRC-32 of the ASCII text "123456789" is `0xCBF43926`. -/
theorem check_value :
    crc32 [0x31#8, 0x32#8, 0x33#8, 0x34#8, 0x35#8, 0x36#8, 0x37#8, 0x38#8, 0x39#8] = 0xCBF43926#32 := by
  decide +kernel

end Crc32
