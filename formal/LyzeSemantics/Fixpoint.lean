namespace LyzeSemantics.Fixpoint

structure FiniteLattice (α : Type) where
  bot : α
  leq : α → α → Prop
  join : α → α → α
  height : Nat
  rank : α → Nat
  leq_refl : ∀ x, leq x x
  leq_trans : ∀ x y z, leq x y → leq y z → leq x z
  leq_antisymm : ∀ x y, leq x y → leq y x → x = y
  bot_le : ∀ x, leq bot x
  join_le_l : ∀ x y, leq x (join x y)
  join_le_r : ∀ x y, leq y (join x y)
  join_lub : ∀ x y z, leq x z → leq y z → leq (join x y) z
  rank_strict : ∀ x y, leq x y → x ≠ y → rank x < rank y
  rank_bound : ∀ x, rank x ≤ height

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_mono_step {α : Type} (L : FiniteLattice α) (f : α → α)
    (hmono : ∀ x y, L.leq x y → L.leq (f x) (f y))
    (n : Nat) (x : α) (hx : L.leq x (f x)) :
    L.leq (iter f n x) (f (iter f n x)) := by
  induction n generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (f x) (hmono x (f x) hx)

theorem iter_below_post_fixpoint {α : Type} (L : FiniteLattice α) (f : α → α)
    (hmono : ∀ x y, L.leq x y → L.leq (f x) (f y))
    (n : Nat) (x p : α) (hxp : L.leq x p) (hp : L.leq (f p) p) :
    L.leq (iter f n x) p := by
  induction n generalizing x with
  | zero => exact hxp
  | succ k ih => exact ih (f x) (L.leq_trans (f x) (f p) p (hmono x p hxp) hp)

theorem iter_reaches_fixpoint_aux {α : Type} (L : FiniteLattice α) (f : α → α)
    (hmono : ∀ x y, L.leq x y → L.leq (f x) (f y))
    (fuel : Nat) (x : α) (hx : L.leq x (f x))
    (hfuel : L.height ≤ L.rank x + fuel) :
    f (iter f fuel x) = iter f fuel x := by
  induction fuel generalizing x with
  | zero =>
    cases Classical.em (f x = x) with
    | inl h => exact h
    | inr hne =>
      have hlt := L.rank_strict x (f x) hx (Ne.symm hne)
      have hb := L.rank_bound (f x)
      omega
  | succ k ih =>
    by_cases hfx : f x = x
    · have hconst : ∀ m, iter f m x = x := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ihm => simp [iter, hfx, ihm]
      simp [iter, hfx, hconst]
    · have hlt := L.rank_strict x (f x) hx (Ne.symm hfx)
      have hnext := hmono x (f x) hx
      exact ih (f x) hnext (by omega)

theorem kleene_lfp_exists_and_least {α : Type} (L : FiniteLattice α) (f : α → α)
    (hmono : ∀ x y, L.leq x y → L.leq (f x) (f y)) :
    let lfp := iter f L.height L.bot
    f lfp = lfp ∧ ∀ p, L.leq (f p) p → L.leq lfp p := by
  refine ⟨?_, ?_⟩
  · exact iter_reaches_fixpoint_aux L f hmono L.height L.bot (L.bot_le (f L.bot)) (by omega)
  · intro p hp
    exact iter_below_post_fixpoint L f hmono L.height L.bot p (L.bot_le p) hp

theorem lfp_unique {α : Type} (L : FiniteLattice α) (f : α → α)
    (x y : α)
    (hx_fix : f x = x) (hx_least : ∀ p, L.leq (f p) p → L.leq x p)
    (hy_fix : f y = y) (hy_least : ∀ p, L.leq (f p) p → L.leq y p) :
    x = y := by
  have hxy : L.leq x y := hx_least y (by rw [hy_fix]; exact L.leq_refl y)
  have hyx : L.leq y x := hy_least x (by rw [hx_fix]; exact L.leq_refl x)
  exact L.leq_antisymm x y hxy hyx

theorem join_comm_confluent {α : Type} (L : FiniteLattice α) (a b : α) :
    L.join a b = L.join b a := by
  exact L.leq_antisymm (L.join a b) (L.join b a)
    (L.join_lub a b (L.join b a) (L.join_le_r b a) (L.join_le_l b a))
    (L.join_lub b a (L.join a b) (L.join_le_r a b) (L.join_le_l a b))

theorem join_assoc_confluent {α : Type} (L : FiniteLattice α) (a b c : α) :
    L.join (L.join a b) c = L.join a (L.join b c) := by
  apply L.leq_antisymm
  · apply L.join_lub
    · apply L.join_lub
      · exact L.join_le_l a (L.join b c)
      · exact L.leq_trans b (L.join b c) (L.join a (L.join b c))
          (L.join_le_l b c) (L.join_le_r a (L.join b c))
    · exact L.leq_trans c (L.join b c) (L.join a (L.join b c))
        (L.join_le_r b c) (L.join_le_r a (L.join b c))
  · apply L.join_lub
    · exact L.leq_trans a (L.join a b) (L.join (L.join a b) c)
        (L.join_le_l a b) (L.join_le_l (L.join a b) c)
    · apply L.join_lub
      · exact L.leq_trans b (L.join a b) (L.join (L.join a b) c)
          (L.join_le_r a b) (L.join_le_l (L.join a b) c)
      · exact L.join_le_r (L.join a b) c

end LyzeSemantics.Fixpoint
