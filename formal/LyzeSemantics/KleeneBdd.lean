namespace LyzeSemantics.KleeneBdd

inductive Truth3 where
  | tFalse
  | tTrue
  | tMaybe
  deriving DecidableEq, Repr

def Truth3.not : Truth3 → Truth3
  | .tFalse => .tTrue
  | .tTrue => .tFalse
  | .tMaybe => .tMaybe

def Truth3.and : Truth3 → Truth3 → Truth3
  | .tFalse, _ => .tFalse
  | _, .tFalse => .tFalse
  | .tTrue, .tTrue => .tTrue
  | _, _ => .tMaybe

def Truth3.or : Truth3 → Truth3 → Truth3
  | .tTrue, _ => .tTrue
  | _, .tTrue => .tTrue
  | .tFalse, .tFalse => .tFalse
  | _, _ => .tMaybe

def gamma3 : Truth3 → Bool → Prop
  | .tFalse, b => b = false
  | .tTrue, b => b = true
  | .tMaybe, _ => True

theorem truth3_not_sound (t : Truth3) (b : Bool) (h : gamma3 t b) :
    gamma3 t.not (!b) := by
  cases t <;> cases b <;> simp [Truth3.not, gamma3] at h ⊢

theorem truth3_or_sound (t1 t2 : Truth3) (b1 b2 : Bool)
    (h1 : gamma3 t1 b1) (h2 : gamma3 t2 b2) :
    gamma3 (t1.or t2) (b1 || b2) := by
  cases t1 <;> cases t2 <;> cases b1 <;> cases b2 <;> simp [Truth3.or, gamma3] at h1 h2 ⊢

theorem truth3_and_sound (t1 t2 : Truth3) (b1 b2 : Bool)
    (h1 : gamma3 t1 b1) (h2 : gamma3 t2 b2) :
    gamma3 (t1.and t2) (b1 && b2) := by
  cases t1 <;> cases t2 <;> cases b1 <;> cases b2 <;> simp [Truth3.and, gamma3] at h1 h2 ⊢

theorem truth3_or_true_left (t : Truth3) :
    Truth3.or .tTrue t = .tTrue := by
  cases t <;> rfl

theorem truth3_or_true_right (t : Truth3) :
    Truth3.or t .tTrue = .tTrue := by
  cases t <;> rfl

theorem truth3_or_comm (t1 t2 : Truth3) :
    t1.or t2 = t2.or t1 := by
  cases t1 <;> cases t2 <;> rfl

theorem truth3_and_comm (t1 t2 : Truth3) :
    t1.and t2 = t2.and t1 := by
  cases t1 <;> cases t2 <;> rfl

structure DualGuard where
  must : Bool
  may : Bool
  deriving DecidableEq, Repr

def DualGuard.valid (g : DualGuard) : Prop :=
  g.must = true → g.may = true

def DualGuard.gFalse : DualGuard := { must := false, may := false }
def DualGuard.gTrue : DualGuard := { must := true, may := true }
def DualGuard.unknown : DualGuard := { must := false, may := true }

def DualGuard.not (g : DualGuard) : DualGuard :=
  { must := !g.may, may := !g.must }

def DualGuard.and (a b : DualGuard) : DualGuard :=
  { must := a.must && b.must, may := a.may && b.may }

def DualGuard.or (a b : DualGuard) : DualGuard :=
  { must := a.must || b.must, may := a.may || b.may }

theorem dual_not_preserves_valid (g : DualGuard) (h : g.valid) :
    g.not.valid := by
  cases g with
  | mk mu ma =>
    cases mu <;> cases ma <;> simp [DualGuard.valid, DualGuard.not] at h ⊢

theorem dual_and_preserves_valid (a b : DualGuard) (ha : a.valid) (hb : b.valid) :
    (a.and b).valid := by
  cases a with
  | mk amu ama =>
    cases b with
    | mk bmu bma =>
      cases amu <;> cases ama <;> cases bmu <;> cases bma <;>
        simp [DualGuard.valid, DualGuard.and] at ha hb ⊢

theorem dual_or_preserves_valid (a b : DualGuard) (ha : a.valid) (hb : b.valid) :
    (a.or b).valid := by
  cases a with
  | mk amu ama =>
    cases b with
    | mk bmu bma =>
      cases amu <;> cases ama <;> cases bmu <;> cases bma <;>
        simp [DualGuard.valid, DualGuard.or] at ha hb ⊢

theorem dual_not_unknown : DualGuard.unknown.not = DualGuard.unknown := by
  decide

theorem dual_not_involutive (g : DualGuard) : g.not.not = g := by
  cases g with
  | mk mu ma =>
    cases mu <;> cases ma <;> rfl

end LyzeSemantics.KleeneBdd
