namespace LyzeSemantics.Intervals

structure IntIv where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def IntIv.mem (x : Int) (i : IntIv) : Prop :=
  i.lo ≤ x ∧ x ≤ i.hi

def addIv (a b : IntIv) : IntIv :=
  { lo := a.lo + b.lo, hi := a.hi + b.hi }

def negIv (a : IntIv) : IntIv :=
  { lo := -a.hi, hi := -a.lo }

def joinIv (a b : IntIv) : IntIv :=
  { lo := min a.lo b.lo, hi := max a.hi b.hi }

def interIv (a b : IntIv) : IntIv :=
  { lo := max a.lo b.lo, hi := min a.hi b.hi }

theorem addIv_sound (a b : IntIv) (x y : Int)
    (hx : a.mem x) (hy : b.mem y) :
    (addIv a b).mem (x + y) := by
  constructor <;> dsimp [addIv, IntIv.mem] at * <;> omega

theorem negIv_sound (a : IntIv) (x : Int) (hx : a.mem x) :
    (negIv a).mem (-x) := by
  constructor <;> dsimp [negIv, IntIv.mem] at * <;> omega

theorem joinIv_sound_left (a b : IntIv) (x : Int) (hx : a.mem x) :
    (joinIv a b).mem x := by
  constructor <;> dsimp [joinIv, IntIv.mem] at * <;> omega

theorem joinIv_sound_right (a b : IntIv) (x : Int) (hx : b.mem x) :
    (joinIv a b).mem x := by
  constructor <;> dsimp [joinIv, IntIv.mem] at * <;> omega

theorem interIv_sound (a b : IntIv) (x : Int)
    (ha : a.mem x) (hb : b.mem x) :
    (interIv a b).mem x := by
  constructor <;> dsimp [interIv, IntIv.mem] at * <;> omega

def i128Max : Int := (2 ^ 127) - 1
def i128Min : Int := -(2 ^ 127)

inductive BigShiftResult where
  | exact (v : Int)
  | posOverflow
  | negOverflow
  | top
  deriving DecidableEq, Repr

def bigIntShlSingleton (a : Int) (b : Int) : BigShiftResult :=
  if a == 0 then .exact 0
  else if b == 0 then .exact a
  else if b < 0 then .top
  else if b <= 126 then
    let shifted := a * (2 ^ b.toNat)
    if shifted <= i128Max && shifted >= i128Min then
      .exact shifted
    else if a > 0 then .posOverflow else .negOverflow
  else
    if a > 0 then .posOverflow else .negOverflow

theorem shl_one_127_is_pos_overflow :
    bigIntShlSingleton 1 127 = .posOverflow := by
  decide

theorem shl_neg_one_127_is_neg_overflow :
    bigIntShlSingleton (-1) 127 = .negOverflow := by
  decide

end LyzeSemantics.Intervals
