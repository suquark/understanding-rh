module

public import RH.Primes.Rounding.Mesh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
Distinct samples below D remain distinct modulo D after multiplication
by any of the cut numerators. Their cross products are integers,
so their logarithms have a uniform gap.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Real

public theorem log_separation {U : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpu : p ≤ U) (hqu : q ≤ U) (hne : p ≠ q) :
    1 / U ≤ |log p - log q| := by
  wlog h : q < p
  · rw [abs_sub_comm]
    exact this hq hp hqu hpu hne.symm ((not_lt.mp h).lt_of_ne hne)
  have hp' : 0 < (p : ℝ) := by positivity
  calc
    _ ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp' hpu
    _ ≤ 1 - (p / (q : ℝ))⁻¹ := by
      rw [inv_div, one_sub_div hp'.ne']
      exact div_le_div_of_nonneg_right (le_sub_iff_add_le'.mpr (by exact_mod_cast h)) hp'.le
    _ ≤ log (p / (q : ℝ)) := one_sub_inv_le_log_of_pos (by positivity)
    _ ≤ _ := by rw [log_div hp'.ne' (by positivity)]; exact le_abs_self _

private theorem cross_mod {p D : ℕ} (hp : p < D) (a : ℕ) :
    p * (D * a + 1) % D = p := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm p D, Nat.add_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hp]

public theorem code_disperses {B δ : ℝ} {N : ℕ} (g : Mesh B N) (D M : ℕ)
    (hcode : ∀ i : Fin N, ∃ a : ℕ,
        exp (g.cut i.val) * ((D:ℝ) * (M:ℝ)+1) = (D:ℝ) * a + 1)
    (P : Finset Nat.Primes) (hp : ∀ p ∈ P, p.val < D)
    (hgap : 6 * δ * ((D:ℝ) * exp B * ((D:ℝ)*M+1)) < 1) (X : ℝ) :
    g.Disperses P (fun p => log p.val - log X) δ := by
  choose a ha using hcode
  let u (n : ℕ) (i : Fin N) := n * (D * a i + 1)
  let C := (D:ℝ) * (M:ℝ)+1
  have hc : 0 < C := by unfold C; positivity
  have eq (n : ℕ) (i : Fin N) : (u n i : ℝ) = n * exp (g.cut i.val) * C := by
    unfold u C
    rw [mul_assoc, ha]
    push_cast
    rfl
  have cap {n : ℕ} (hn : n < D) (i : Fin N) :
      (u n i : ℝ) ≤ (D:ℝ) * exp B * C := by
    rw [eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr hn.le) (exp_le_exp.mpr ((g.mono i.isLt.le).trans_eq g.last))
        (exp_pos _).le (by positivity)) hc.le
  have lg {n : ℕ} (hn : 0 < n) (i : Fin N) :
      log (u n i) = log n + g.cut i.val + log C := by
    rw [eq, log_mul (by positivity) hc.ne', log_mul (by positivity) (exp_pos _).ne', log_exp]
  intro t k p h₁ q h₂ i j hpi hqj
  have hD : 0 < D := lt_trans p.property.pos (hp p h₁)
  have hh : 6 * δ < 1 / ((D:ℝ) * exp B * C) :=
    (lt_div_iff₀ (by positivity)).mpr hgap
  have hn : 0 < u p.val j := Nat.mul_pos p.property.pos (Nat.succ_pos _)
  have hm : 0 < u q.val i := Nat.mul_pos q.property.pos (Nat.succ_pos _)
  suffices e : u p.val j = u q.val i by
    apply Subtype.ext
    exact (cross_mod (hp p h₁) (a j)).symm.trans
      ((congrArg (· % D) e).trans (cross_mod (hp q h₂) (a i)))
  by_contra hne
  have he := hh.trans_le (log_separation hn hm (cap (hp p h₁) j) (cap (hp q h₂) i) hne)
  rw [lg p.property.pos,lg q.property.pos] at he
  simp only [Mesh.left, abs_le] at hpi hqj
  exact he.not_ge (abs_le.mpr (by constructor <;> linarith only [hpi,hqj]))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
