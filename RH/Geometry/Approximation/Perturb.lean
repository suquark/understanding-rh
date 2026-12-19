module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Basic

/-!
# Tiny downward perturbations

One can make intercepts pairwise distinct by arbitrarily small strictly
downward changes.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Pair

open Function

/-- Use one approximation per intercept. The units are γ = ε/3.
    Inside each integer interval the residue stores the index of the row. -/
lemma perturb_grid {ι : Type*} {n : ℕ} (j : ι ↪ Fin n) (f : ι → Pair)
    {γ : ℝ} (hγ : 0 < γ) (a : ι → ℝ)
    (ha : ∀ i, |(f i).b / γ - a i| ≤ 1/4) :
    let m (i : ι) := ((j i).val : ℤ) + n * (round (a i) - 2)
    let g (i : ι) : Pair := ⟨(f i).site, ((m i : ℝ) / n) * γ⟩
    Injective (fun i => (g i).b) ∧
    ∀ i P, f i P - 3 * γ < g i P ∧ g i P < f i P := by
  intro m g
  have hn (i : ι) : 0 < (n : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (j i).isLt
  constructor
  · intro x y he
    have h : m x = m y := Int.cast_injective
      (div_left_inj' (hn x).ne' |>.mp (mul_right_cancel₀ hγ.ne' he))
    have red (i : ι) : m i % n = (j i).val :=
      (Int.add_mul_emod_self_left ..).trans
        (Int.emod_eq_of_lt (by simp) (Int.ofNat_lt.mpr (j i).isLt))
    have e := (red x).symm.trans ((congrArg (· % (n : ℤ)) h).trans (red y))
    exact j.injective (Fin.ext (by exact_mod_cast e))
  · intro i P
    have h := abs_le.mp (ha i)
    have e := abs_le.mp (abs_sub_round (a i))
    have u : ((j i).val : ℝ) < n := by exact_mod_cast (j i).isLt
    have lo : (f i).b / γ - 3 < (m i : ℝ) / n := by
      rw [lt_div_iff₀ (hn i)]
      push_cast [m]
      nlinarith [hn i, Nat.cast_nonneg (α:=ℝ) (j i).val]
    have hi : (m i : ℝ) / n < (f i).b / γ := by
      rw [div_lt_iff₀ (hn i)]
      push_cast [m]
      nlinarith [hn i]
    have l := mul_lt_mul_of_pos_right lo hγ
    have u' := mul_lt_mul_of_pos_right hi hγ
    rw [sub_mul, div_mul_cancel₀ _ hγ.ne'] at l
    rw [div_mul_cancel₀ _ hγ.ne'] at u'
    simp only [apply_def, g]
    constructor <;> linarith

lemma exists_b_injective_approx {ι : Type*} [Finite ι] (f : ι → Pair) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ι → Pair, Injective (fun i => (g i).b) ∧
      ∀ i P, f i P - ε < g i P ∧ g i P < f i P := by
  let := Fintype.ofFinite ι
  have h := perturb_grid (Fintype.equivFin ι).toEmbedding f (by positivity : 0 < ε / 3)
    (fun i => (f i).b / (ε / 3)) (by simp)
  rw [show 3 * (ε / 3) = ε by ring] at h
  exact ⟨_, h⟩

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
