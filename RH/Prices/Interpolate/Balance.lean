module
public import RH.Prices.Interpolate.Gap

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows

def ratio (D : ℕ) (j : Fin (4*D+1)) : ℚ := (j.val:ℚ)/(4*D:ℕ)

theorem ratio_range {D : ℕ} (hD : 0 < D) (j : Fin (4*D+1)) :
    ratio D j ∈ Set.Icc 0 1 := by
  have n : (0:ℚ) < (↑(4*D:ℕ):ℚ) := by positivity
  exact ⟨div_nonneg (Nat.cast_nonneg _) n.le, (div_le_one n).mpr
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt))⟩

def offset (d : Distance (Fin 4)) (t : ℝ) :=
  d 0 1 - d 2 1 + d 0 2 - 2*t*d 0 2

theorem pick {D : ℕ} (hD : 0 < D) {d : Distance (Fin 4)} (m : IsPseudo d)
    (g : separated D d) :
    ∃ j : Fin (4*D+1), offset d (ratio D j) ∈ Set.Icc 0 (1/(D:ℝ)/2) := by
  let n := 4*D
  have np : 0 < (n:ℝ) := by unfold n; positivity
  let a := d 0 1 - d 2 1 + d 0 2
  let s := 2*d 0 2/(n:ℝ)
  have low : 0 ≤ a := by unfold a; linarith only [m.triangle 2 0 1,m.comm 2 0]
  have high : a ≤ 2*d 0 2 := by unfold a; linarith only [m.triangle 0 2 1]
  have step : s ≤ 1/(D:ℝ)/2 := by
    apply (div_le_iff₀ np).mpr
    have bound : 1/(D:ℝ)/2*n = 2 := by unfold n; push_cast; field_simp; ring
    linarith only [bound,g.1 0 2]
  let P (k : ℕ) := (k:ℝ)*s ≤ a
  let j := Nat.findGreatest P n
  have jl : j ≤ n := Nat.findGreatest_le _
  have keep : P j := Nat.findGreatest_spec (Nat.zero_le n)
    (show P 0 by simpa only [P,Nat.cast_zero,zero_mul] using low)
  refine ⟨⟨j,Nat.lt_succ_iff.mpr jl⟩,?_⟩
  have eq : (ratio D ⟨j,Nat.lt_succ_iff.mpr jl⟩ : ℝ) = (j:ℝ)/n := by
    unfold ratio n; push_cast; rfl
  rw [offset,eq,show 2*((j:ℝ)/n)*d 0 2 = j*s by unfold s; ring]
  refine ⟨sub_nonneg.mpr keep,?_⟩
  change a - j*s ≤ _
  rcases jl.eq_or_lt with last | next
  · rw [last,show (n:ℝ)*s = 2*d 0 2 from mul_div_cancel₀ _ np.ne']
    exact (sub_nonpos.mpr high).trans (by positivity)
  have stop : ¬P (j+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self j) next
  unfold P at stop
  push_cast at stop
  linarith only [stop,step]

end InsertRows
