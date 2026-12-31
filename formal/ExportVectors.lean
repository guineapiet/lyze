import LyzeSemantics

open LyzeSemantics.CanonF64
open LyzeSemantics.KleeneBdd
open LyzeSemantics.Intervals
open LyzeSemantics.Lattice

private def truth3Name : Truth3 → String
  | .tFalse => "false"
  | .tTrue => "true"
  | .tMaybe => "maybe"

private def baseTyName : BaseTy → String
  | .never => "never"
  | .num => "number"
  | .str => "string"
  | .bigint => "bigint"
  | .null => "null"
  | .unknown => "unknown"

private def bigShiftName : BigShiftResult → String
  | .exact v => s!"exact:{v}"
  | .posOverflow => "pos_overflow"
  | .negOverflow => "neg_overflow"
  | .top => "top"

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + n - 10)

private def toHex64 (v : BitVec 64) : String :=
  let rec loop (k : Nat) (acc : String) : String :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let shift := k' * 4
      let nib := ((v.toNat >>> shift) &&& 0xf)
      loop k' (acc.push (hexDigit nib))
  "0x" ++ loop 16 ""

def main : IO Unit := do
  let canonInputs : List (BitVec 64) := [
    0x0000000000000000#64,
    0x8000000000000000#64,
    0x3ff0000000000000#64,
    0xbff0000000000000#64,
    0x7ff0000000000000#64,
    0xfff0000000000000#64,
    0x7ff8000000000000#64,
    0x7ff8000000000001#64,
    0xfff8000000000042#64,
    0x7ff0000000000001#64,
    0xffffffffffffffff#64
  ]
  for x in canonInputs do
    let c := canonBits x
    let s := sameValueZero x
    let z := jsStrictEqZero x
    IO.println s!"\{\"kind\":\"canon_f64\",\"in\":\"{toHex64 x}\",\"canon\":\"{toHex64 c}\",\"svz\":\"{toHex64 s}\",\"eq_zero\":{z}}"

  let t3s : List Truth3 := [.tFalse, .tTrue, .tMaybe]
  for a in t3s do
    IO.println s!"\{\"kind\":\"truth3_not\",\"a\":\"{truth3Name a}\",\"out\":\"{truth3Name a.not}\"}"
    for b in t3s do
      IO.println s!"\{\"kind\":\"truth3_bin\",\"a\":\"{truth3Name a}\",\"b\":\"{truth3Name b}\",\"and\":\"{truth3Name (a.and b)}\",\"or\":\"{truth3Name (a.or b)}\"}"

  let shiftInputs : List (Int × Int) := [
    (0, 1000),
    (1, 0),
    (1, 10),
    (1, 126),
    (1, 127),
    (-1, 126),
    (-1, 127),
    (2, 126),
    (5, -1)
  ]
  for (a, b) in shiftInputs do
    IO.println s!"\{\"kind\":\"bigint_shl\",\"a\":{a},\"b\":{b},\"out\":\"{bigShiftName (bigIntShlSingleton a b)}\"}"

  let tys : List BaseTy := [.never, .num, .str, .bigint, .null, .unknown]
  for a in tys do
    for b in tys do
      IO.println s!"\{\"kind\":\"lattice\",\"a\":\"{baseTyName a}\",\"b\":\"{baseTyName b}\",\"leq\":{a.leq b},\"meet\":\"{baseTyName (a.meet b)}\",\"join\":\"{baseTyName (a.join b)}\"}"
