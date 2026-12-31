namespace LyzeSemantics.Lattice

inductive BaseTy where
  | never
  | num
  | str
  | bigint
  | null
  | unknown
  deriving DecidableEq, Repr

def BaseTy.leq : BaseTy → BaseTy → Bool
  | .never, _ => true
  | _, .unknown => true
  | a, b => a == b

def BaseTy.join : BaseTy → BaseTy → BaseTy
  | .never, b => b
  | a, .never => a
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | a, b => if a == b then a else .unknown

def BaseTy.meet : BaseTy → BaseTy → BaseTy
  | .never, _ => .never
  | _, .never => .never
  | .unknown, b => b
  | a, .unknown => a
  | a, b => if a == b then a else .never

def BaseTy.rank : BaseTy → Nat
  | .never => 0
  | .num | .str | .bigint | .null => 1
  | .unknown => 2

theorem leq_refl (a : BaseTy) : a.leq a = true := by
  cases a <;> rfl

theorem leq_trans (a b c : BaseTy) :
    a.leq b = true → b.leq c = true → a.leq c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem leq_antisymm (a b : BaseTy) :
    a.leq b = true → b.leq a = true → a = b := by
  cases a <;> cases b <;> decide

theorem meet_comm (a b : BaseTy) : a.meet b = b.meet a := by
  cases a <;> cases b <;> rfl

theorem join_comm (a b : BaseTy) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem meet_le_left (a b : BaseTy) : (a.meet b).leq a = true := by
  cases a <;> cases b <;> rfl

theorem meet_le_right (a b : BaseTy) : (a.meet b).leq b = true := by
  cases a <;> cases b <;> rfl

theorem join_ge_left (a b : BaseTy) : a.leq (a.join b) = true := by
  cases a <;> cases b <;> rfl

theorem join_ge_right (a b : BaseTy) : b.leq (a.join b) = true := by
  cases a <;> cases b <;> rfl

theorem strict_step_increases_rank (a b : BaseTy)
    (h1 : a.leq b = true) (h2 : a ≠ b) : a.rank < b.rank := by
  cases a <;> cases b <;> simp_all [BaseTy.leq, BaseTy.rank]

theorem acc_bounded_chain (a b c d : BaseTy)
    (h1 : a.leq b = true) (n1 : a ≠ b)
    (h2 : b.leq c = true) (n2 : b ≠ c)
    (h3 : c.leq d = true) (n3 : c ≠ d) : False := by
  have r1 := strict_step_increases_rank a b h1 n1
  have r2 := strict_step_increases_rank b c h2 n2
  have r3 := strict_step_increases_rank c d h3 n3
  have hmax : d.rank ≤ 2 := by cases d <;> decide
  omega

end LyzeSemantics.Lattice
