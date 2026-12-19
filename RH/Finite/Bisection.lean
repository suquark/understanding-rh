module
public import Mathlib.Data.Nat.Find

namespace OAI.NumberTheory.FiniteCut

/-- Try the binary digits of the index from high to low. -/
@[expose] public def digits (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ → ℕ
  | 0, a => a
  | j+1, a =>
    let b := a + 2^j
    digits P j (if P b then b else a)

/-- A failing right endpoint is enough for a bracket. -/
public theorem border (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (h : ¬P (2^n)) :
    let i := digits P n 0
    (i ≠ 0 → P i) ∧ ¬ P (i+1) := by
  have step (n a : ℕ) (lo : a ≠ 0 → P a) (hi : ¬ P (a+2^n)) :
      let i := digits P n a
      (i ≠ 0 → P i) ∧ ¬ P (i+1) := by
    induction n generalizing a with
    | zero => exact ⟨lo,hi⟩
    | succ j ih =>
      rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc] at hi
      simp only [digits]
      split
      · exact ih _ (fun _ => by assumption) hi
      · exact ih _ lo (by assumption)
  exact step _ 0 (by simp) (by simpa using h)

@[expose] public def bisect (P : ℕ → Prop) [DecidablePred P] (u : ℕ) :=
  digits (fun i => i ≤ u ∧ P i)

public theorem bisect_eq (P : ℕ → Prop) [DecidablePred P] (u : ℕ)
    (mono : ∀ a b, a ≤ b → P b → P a) :
    bisect P u (u.log2 + 1) 0 = Nat.findGreatest P u := by
  let i := bisect P u (u.log2 + 1) 0
  obtain ⟨lo, hi⟩ := border (fun j => j ≤ u ∧ P j) (u.log2+1)
    (fun h => (Nat.not_le.mpr Nat.lt_log2_self) h.1)
  apply Eq.symm
  refine Nat.findGreatest_eq_iff.mpr ⟨?_,fun e => (lo e).2,?_⟩
  · exact le_of_not_gt fun h => (Nat.not_le.mpr h) (lo (Nat.ne_of_gt (Nat.zero_lt_of_lt h))).1
  · intro j hj h' hp
    exact hi ⟨Nat.le_trans hj h', mono (i+1) j hj hp⟩

end OAI.NumberTheory.FiniteCut
