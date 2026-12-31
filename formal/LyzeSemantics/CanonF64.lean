import Std.Tactic.BVDecide

namespace LyzeSemantics.CanonF64

def canonNanBits : BitVec 64 := 0x7ff8000000000000#64
def posZeroBits : BitVec 64 := 0x0000000000000000#64
def negZeroBits : BitVec 64 := 0x8000000000000000#64
def expMask : BitVec 64 := 0x7ff0000000000000#64
def fracMask : BitVec 64 := 0x000fffffffffffff#64

def isNaNBits (b : BitVec 64) : Bool :=
  (b &&& expMask) == expMask && (b &&& fracMask) != 0#64

def canonBits (b : BitVec 64) : BitVec 64 :=
  if isNaNBits b then canonNanBits else b

def sameValueZero (b : BitVec 64) : BitVec 64 :=
  let c := canonBits b
  if c == negZeroBits then posZeroBits else c

def isAnyZero (b : BitVec 64) : Bool :=
  b == posZeroBits || b == negZeroBits

def jsStrictEqZero (b : BitVec 64) : Bool :=
  isAnyZero (canonBits b)

theorem canonBits_idempotent (b : BitVec 64) :
    canonBits (canonBits b) = canonBits b := by
  unfold canonBits isNaNBits canonNanBits expMask fracMask
  bv_decide

theorem negZero_ne_posZero :
    canonBits negZeroBits ≠ canonBits posZeroBits := by
  decide

theorem canonBits_nan_eq (b : BitVec 64) (h : isNaNBits b = true) :
    canonBits b = canonNanBits := by
  unfold canonBits
  simp [h]

theorem sameValueZero_negZero :
    sameValueZero negZeroBits = posZeroBits := by
  decide

theorem sameValueZero_idempotent (b : BitVec 64) :
    sameValueZero (sameValueZero b) = sameValueZero b := by
  unfold sameValueZero canonBits isNaNBits canonNanBits negZeroBits posZeroBits expMask fracMask
  bv_decide

theorem jsStrictEqZero_pos_and_neg :
    jsStrictEqZero posZeroBits = true ∧ jsStrictEqZero negZeroBits = true := by
  decide

theorem jsStrictEqZero_nan_false :
    jsStrictEqZero canonNanBits = false := by
  decide

end LyzeSemantics.CanonF64
