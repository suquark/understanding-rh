module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public import RH.Geometry.Approximation.Basic
public import RH.Geometry.Reflection.Probes.Cover
public import RH.Geometry.Integration.Upper

/-!
# Filling a deficit on a momentum shell

PL probe profiles dominating an affine read on one shell (with a strict margin),
tapered to zero outside a strip of given width. Bound the cost of both strips
by charging the two strips and the interior separately.
-/

open Filter ArcCost Set OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

noncomputable section

variable {ρ : Plane → ℝ}

/-- The normalized area of both padding strips has an elementary
linear error bound in their thickness. -/
private theorem strip_error {A h q : ℝ} (ha : 0 < A) (hq : 1 < q)
    (hh : 0 < h) (hu : h < 1/2) :
    (A + 2*h) * (Real.log (q+h) - Real.log (1-h)) - A * Real.log q ≤
    h * (3*(A+1)+2*q) := by
  have hq0 := zero_lt_one.trans hq
  have h1 : 0 < 1-h := by linarith
  have out := Real.log_le_sub_one_of_pos (div_pos (add_pos hq0 hh) hq0)
  rw [Real.log_div (add_pos hq0 hh).ne' hq0.ne'] at out
  have ou : (q+h)/q ≤ 1+h := (div_le_iff₀ hq0).2 (by nlinarith)
  have inn := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at inn
  have iu : (1-h)⁻¹ ≤ 1+2*h := (inv_le_iff_one_le_mul₀ h1).2 (by nlinarith)
  have e : Real.log (q+h) - Real.log (1-h) ≤ Real.log q + 3*h := by
    linarith only [out,ou,inn,iu]
  have lg := Real.log_le_sub_one_of_pos hq0
  have diff := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ A+2*h)
  nlinarith only [diff,mul_le_mul_of_nonneg_left lg hh.le,hh,
    mul_lt_mul_of_pos_right hu hh]

/-- Move a momentum into the shell by dividing by a power. -/
private theorem exists_on_shell
    (hρ : ∀ (a : ℝ), 0 ≤ a → ∀ X, ρ (a • X) = a * ρ X)
    {q : ℝ} (hq : 1 < q) (X) (hX : 1 ≤ ρ X) :
    ∃ n : ℕ, ρ ((q ^ n)⁻¹ • X) ∈ Icc 1 q := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hX hq
  have hp := pow_pos (zero_lt_one.trans hq) n
  use n
  rw [hρ _ (inv_nonneg.mpr hp.le)]
  constructor
  · rwa [le_inv_mul_iff₀ hp, mul_one]
  · rw [inv_mul_le_iff₀ hp, ← pow_succ]
    exact hhi.le

/-- The additional charge is 2h times ρ on the original shell and
(A+2h) times ρ on the two new strips. -/
private theorem padding {ρ : PL} {q h A I D₀ : ℝ}
    (shape : Annulus ρ ρ I) (hq : 1 < q) (hh : 0 < h) (hu : h < 1/2)
    (v : Plane) (hA : 0 < A) (hav : ∀ X, ⟪v, X⟫_ℝ ≤ A * ρ X)
    {g : Plane → ℝ} (hgn : 0 ≤ g)
    (hg : Allowance ((ρ ⁻¹' Icc 1 q).indicator (fun P => max 0 (⟪v, P⟫_ℝ - g P))) D₀)
    (f : PL) (hf : ∀ X, f X ≤ max 0 (⟪v, X⟫_ℝ + h))
    (hz : ∀ X, ρ X ∉ Icc (1-h) (q+h) → f X = 0) :
    Allowance (fun X => max 0 (f X - g X))
      (D₀ + ((A + 2*h) * (Real.log (q+h) - Real.log (1-h)) - A * Real.log q) * I) := by
  let S := ρ ⁻¹' Icc 1 q
  let U := ρ ⁻¹' Icc (1-h) (q+h)
  let D (X : Plane) := max 0 (⟪v, X⟫_ℝ - g X)
  have edges := shape.trim (s:=A+2*h) (t:=A) (a:=1-h) (d:=q+h) shape
    (by linarith) (by linarith) hq.le (by linarith) (fun _ e => e) (by positivity) hA.le
    (fun X => mul_le_mul_of_nonneg_right (by linarith) (shape.nn X))
  rw [Real.log_one,sub_zero] at edges
  have total := hg.add edges
  convert total.weaken (g:=fun X => max 0 (f X - g X)) ?_ using 1
  · ring
  intro X
  change max 0 (f X - g X) ≤ S.indicator D X + ((A+2*h)*U.indicator (⇑ρ) X -
    A * S.indicator (⇑ρ) X)
  have hx := hf X
  have hgx : 0 ≤ g X := hgn X
  by_cases hX : X ∈ U
  · have hr : 1-h ≤ ρ X := hX.1
    have hhx : h ≤ 2*h * ρ X := by nlinarith
    rw [indicator_of_mem hX]
    by_cases hs : X ∈ S
    · rw [indicator_of_mem hs, indicator_of_mem hs]
      unfold D
      have h1 := le_max_left 0 (⟪v, X⟫_ℝ - g X)
      have h2 := le_max_right 0 (⟪v, X⟫_ℝ - g X)
      apply max_le
      · linarith
      · rcases le_max_iff.mp hx with h0|h1' <;> linarith
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]
      have hr' := mul_nonneg hA.le (show 0 ≤ ρ X by linarith)
      apply max_le
      · linarith
      · rcases le_max_iff.mp hx with h0|h1' <;> linarith [hav X]
  · have hs : X ∉ S := fun hS => hX
      ⟨le_trans (by linarith : 1-h ≤ 1) hS.1, le_trans hS.2 (by linarith : q ≤ q+h)⟩
    rw [hz X hX, indicator_of_notMem hs, indicator_of_notMem hs, indicator_of_notMem hX,
      max_eq_left (sub_le_self _ hgx)]
    simp

end

/-- One probe of width h suffices. Its excess payment is an explicit scalar,
given an allowance for the depth deficit on the shell. -/
public theorem shell_cover
    {q : ℕ} (hq : (1 : ℝ) < q)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ X, 0 ≤ ρ X)
    (v : Plane) (bound : ∀ X, ‖X‖ = 1 → ρ X ≤ 1)
    (A : ℝ)
    (hA : 0 < A) (hAv : ∀ X, ⟪v, X⟫_ℝ ≤ A * ρ X)
    {g : Plane → ℝ} (hgn : 0 ≤ g)  {D : ℝ}
    (hg : Allowance ((ρ ⁻¹' Icc 1 (q:ℝ)).indicator (fun P => max 0 (⟪v, P⟫_ℝ - g P))) D)
    {e : ℝ} (he : 0 < e) :
    ∃ (f : PL) (h d : ℝ), f 0 ≤ 0 ∧ 0 < h ∧ FrobCover q (fun X => f X - h) v A ∧
      Allowance (fun X => max 0 (f X - g X)) d ∧ d + h ≤ D + e := by
  let M : ℝ := A * q + 1
  let d := 0 ⊔ ((PL.const 1 - ρ) ⊔ (ρ - PL.const q))
  obtain ⟨I,valI⟩ := (Pieces.pl ρ).admits
  have shape : Annulus ρ ρ I := by
    exact ⟨Pieces.pl ρ,Pieces.pl ρ,valI,hp,fun r hr => hρ r hr.le,fun r hr => hρ r hr.le,bound⟩
  have Ipos := shape.mpos
  have Icap : I ≤ 4 := by
    have e := circle.compare valI (circle.const 1) fun x _ => bound _ (point_one x)
    simpa using e.trans (by simpa using Real.pi_le_four : Real.pi*1 ≤ 4)
  let L := 3*(A+1)+2*q
  have hL : 0 < L := by unfold L; positivity
  let C := 1+4*L
  have hC : 0 < C := by unfold C; positivity
  let h := min (1/4) (e/C)
  have hh : 0 < h := by unfold h; positivity
  have hu : h < 1/2 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  have he' : h*C ≤ e := (le_div_iff₀ hC).mp (min_le_right ..)
  have area : ((A + 2*h) * (Real.log (q+h) - Real.log (1-h)) - A * Real.log q) * I ≤
      h*L*4 := (mul_le_mul_of_nonneg_right (strip_error hA hq hh hu) Ipos).trans
        (mul_le_mul_of_nonneg_left Icap (mul_pos hh hL).le)
  have budget : D +
      ((A + 2*h) * (Real.log (q+h) - Real.log (1-h)) - A * Real.log q) * I + h ≤ D + e := by
    unfold C at he'
    linarith only [he',area]
  let f : PL := 0 ⊔ ((PL.const M - (M / h) • d) ⊓ Pair.pl ⟨v, h⟩)
  have formula (X) : f X = max 0 (min
      (M - M / h * max 0 (max (1 - ρ X) (ρ X - q))) (⟪v, X⟫_ℝ + h)) := rfl
  have hz (X) (hx : ρ X ∉ Icc (1-h) (q+h)) : f X = 0 := by
    rw [formula]
    apply max_eq_left
    apply min_le_of_left_le
    rw [sub_nonpos]
    have hd : h ≤ max 0 (max (1 - ρ X) (ρ X - q)) := by
      apply le_max_of_le_right
      contrapose! hx
      rw [max_lt_iff] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (div_mul_cancel₀ M hh.ne').symm.le.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  refine ⟨f,h,_,?_,hh,?_,
    (padding shape hq hh hu v hA hAv hgn hg f
      (fun X => max_le_max le_rfl (min_le_right ..)) hz),budget⟩
  · have h0 : ρ 0 = 0 := by simpa using hρ 0 le_rfl 0
    exact (hz 0 (fun h' => by linarith [h'.1])).le
  · intro X hX
    have hl : 1 ≤ ρ X := le_of_mul_le_mul_left (by simpa using hX.le.trans (hAv X)) hA
    obtain ⟨i, hi⟩ := exists_on_shell hρ hq X hl
    refine ⟨i, ?_⟩
    rw [le_sub_iff_add_le, formula, max_eq_left
      (max_le (sub_nonpos.mpr hi.1) (sub_nonpos.mpr hi.2)), mul_zero, sub_zero]
    apply le_max_of_le_right
    exact le_min (add_le_add ((hAv _).trans (mul_le_mul_of_nonneg_left hi.2 hA.le))
      (by linarith : h ≤ 1)) le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
