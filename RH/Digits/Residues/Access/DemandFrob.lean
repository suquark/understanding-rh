module
public import RH.Digits.Residues.Access.DemandTapCopy
public import RH.Geometry.Reflection.Probes.Cover
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
import RH.Geometry.Approximation.Cut
import RH.Coefficients.Bose.TapPL
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import RH.Coefficients.Masks.Reindex
import RH.Coefficients.Masks.Read
import RH.Coefficients.Masks.Integrable
import Mathlib.Data.Nat.Log
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor
open Finset Graded Panel Bose
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v₀ : AbsoluteValue K ℝ} (P : Family G v₀ (id : Plane → Plane))
  (hv : IsNonarchimedean v₀)

variable {q : ℕ} [Fact q.Prime] {L X : Type} [Finite L] [Finite X]
open BoseMeasure
open scoped InnerProductSpace
include hv in
theorem local_frob [Nonempty L] (φ : ZMod q →+* K) (small : ∀ x, v₀ (φ x) ≤ 1)
    (T : Bose (ZMod q) L X)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
    {z : L → ZMod q} {f : PL} (hz : T.Read (Signal.C z) f)
    (hf : f 0 < 0)
    {A : ℝ} (hA : 0 < A) {v : Plane} (h : FrobCover q f v A)
    (S : Finset (ZMod q)) (hS : ∀ l, z l ∈ S)
    (tap : ∀ (a : OAI.NumberTheory.ExtendedRiemannHypothesis.Pair) {g : PL}, T.Read (Signal.C z) g → a.b < g 0 →
      P.bose φ t (T.addTap a (Signal.C z)) w ≤ P.bose φ t T w + value G (quote t (a.pl - g)⁺)) :
    P.bose φ t (T.setLabel (T.label ⊔ View.copy v z)) w ≤
      P.bose φ t T w + value G (A * S.card / t) := by
  have hcopy := P.local_copy hv φ small T ht w z S hS v hA.le
  apply hcopy.trans
  -- Dilation by q^i using Frobenius. At fixed scale the max through n
  -- is available for all n.
  let H (i : ℕ) := f.rescale (((q : ℝ) ^ i)⁻¹)
  let g (n : ℕ) := 0 ⊔ finSup (fun i : Fin (n + 1) => H i)
  have h0 (n P') : 0 ≤ g n P' := le_max_left ..
  have hr (n) : T.Read (Signal.C z) (g n) := by
    refine .sup ?_ (.finSup fun i => ?_)
    · simpa only [OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_zero] using Read.tap (Taps.center (T := T) z)
    · have hzpow : z ^ q ^ (i : ℕ) = z := funext fun l => ZMod.pow_card_pow (z l)
      have hz' := hz.frob q i
      rwa [← map_pow, hzpow] at hz'
  let a : OAI.NumberTheory.ExtendedRiemannHypothesis.Pair := ⟨v, -A⟩
  have ha : a.b < 0 := neg_neg_of_pos hA
  have hp : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hh : ∀ n i : ℕ, i ≤ n → ∀ P, (q : ℝ)^i * f (((q : ℝ)^i)⁻¹ • P) ≤ g n P := by
    intro n i hi X'
    have hle : H i ≤ g n :=
      le_sup_of_le_right (le_finSup (fun j : Fin (n + 1) => H j) ⟨i, Nat.lt_succ_of_le hi⟩)
    simpa only [H, PL.rescale_apply, div_eq_inv_mul, inv_inv] using hle X'
  -- All masks share a single radial cutoff. An additional dilation can
  -- contribute only outside the disk of radius q^n r.
  obtain ⟨K₀,hL⟩ := f.exists_lipschitz
  let r := -f 0 / ((K₀:ℝ)+1)
  have rp : 0 < r := div_pos (neg_pos.mpr hf) (by positivity)
  have dark (Y : Plane) (hY : ‖Y‖ ≤ r) : f Y ≤ 0 := by
    have h₁ : |f Y - f 0| ≤ K₀ * ‖Y‖ := by
      simpa only [Real.dist_eq,dist_zero_right] using hL.dist_le_mul Y 0
    have h₂ := (le_div_iff₀ (by positivity : 0 < (K₀:ℝ)+1)).mp hY
    linarith only [(abs_le.mp h₁).2,h₂,norm_nonneg Y]
  let C := 32*t*‖v‖ / (A/t * r)
  let n := Nat.clog q ⌈C⌉₊
  have cut : C ≤ (q:ℝ)^n := (Nat.le_ceil _).trans (by
    exact_mod_cast Nat.le_pow_clog (show 1 < q by exact_mod_cast hp) ⌈C⌉₊)
  have q0 := zero_lt_one.trans hp
  have bd : quote t (a.pl - g n)⁺ ≤ A/t := by
    have R := mul_pos (pow_pos q0 n) rp
    have budget : 32*t*‖v‖ / ((q:ℝ)^n * r) ≤ A/t := by
      rw [div_le_iff₀ R]
      exact ((div_le_iff₀ (mul_pos (div_pos hA ht) rp)).mp cut).trans_eq (by ring)
    refine (Paid.bound (Paid.radial ht R (norm_nonneg v) ?_ ?_) (by positivity)).trans budget
    · intro X hX
      apply le_of_eq
      apply posPart_eq_zero.mpr
      rw [PL.sub_apply, OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply]
      change ⟪v,X⟫_ℝ + -A - g n X ≤ 0
      rcases le_or_gt ⟪v,X⟫_ℝ A with hx | hx
      · linarith only [hx,h0 n X]
      obtain ⟨i,hi⟩ := h X hx
      have hq := pow_pos q0 i
      rw [real_inner_smul_right, inv_mul_le_iff₀ hq] at hi
      rcases le_or_gt i n with hn | hn
      · linarith only [hi,hh n i hn X,hA]
      have hY : ‖((q:ℝ)^i)⁻¹ • X‖ ≤ r := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),inv_mul_le_iff₀ hq]
        exact hX.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp.le hn.le) rp.le)
      exact False.elim ((hA.trans hx).not_ge (hi.trans (mul_nonpos_of_nonneg_of_nonpos
        hq.le (dark _ hY))))
    · intro X
      change (⟪v,X⟫_ℝ + -A - g n X)⁺ ≤ ‖v‖ * ‖X‖
      exact max_le (by linarith only [real_inner_le_norm v X,h0 n X,hA])
        (by positivity)

  have hS0 := Finset.card_pos.mpr (show S.Nonempty from
    ⟨z (Classical.arbitrary L), hS _⟩)
  have split : A * S.card / t = A / t + A * (S.card - 1 : ℕ) / t := by
    rw [Nat.cast_sub hS0, Nat.cast_one]
    ring
  rw [split, value_add, ← add_assoc]
  exact add_le_add_left
    ((tap a (hr n) (ha.trans_le (h0 n 0))).trans
      (add_le_add_right (value_le bd) _)) _

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
