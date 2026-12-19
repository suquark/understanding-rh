module

public import RH.Bounds.PrimePowers.Readout.Defs
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Geometry.Width.Axis
import RH.Bounds.PrimePowers.Readout.Change
import RH.Geometry.Reflection.Probes.Cover
import RH.Bounds.PrimePowers.Readout.Defs
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import RH.Coefficients.Bose.Coeff

/-!
# Residue extraction costs

Combine reads at a collection of masks and use Frobenius after reduction.
-/

open OAI.NumberTheory.Transcendence.Tensor Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

variable {R L α K : Type} [CommRing R] [Finite α] [Field K]

/-- Mask profiles at a label signal cover all sufficiently large
horizontal momenta up to contraction by a power. -/
@[expose] public def Reach {R L α : Type} (q : ℕ) (v : ℝ)
    (M : α → Mask) (x : α → L → R) (z : L → R) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (i : α), x i = z ∧
    ∀ p : Plane, p 0 = s / q ^ n → v * p 0 ≤ (M i).profile p

variable {q : ℕ} {v : ℝ} {M : α → Mask} {x : α → L → R} {z : L → R}

/-- A permitted radius has depth at most B. Scaling a query up until
eventual coverage applies cannot skip a power once its depth exceeds B/q. -/
public lemma dilation_cut {q v B : ℝ} (hq : 1 < q) (hv : 0 < v) (hb : 0 < B)
    {good : ℝ → Prop} (bound : ∀ y, good y → v * y ≤ B)
    (h : ∀ᶠ s : ℝ in atTop, ∃ n : ℕ, good (s / q ^ n))
    {s : ℝ} (hs : B / q < v * s) :
    ∃ k : ℕ, good (s / q ^ k) := by
  have qp : 0 < q := zero_lt_one.trans hq
  have pos := (div_pos hb qp).trans hs
  have sp := pos_of_mul_pos_right pos hv.le
  obtain ⟨m,n,hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop sp).eventually h).exists
  change good (s * q^m / q^n) at hn
  rcases le_or_gt m n with le | lt
  · refine ⟨n-m, ?_⟩
    rwa [pow_sub₀ q qp.ne' le, div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc,
      ← div_eq_mul_inv]
  · have e := bound _ hn
    rw [div_eq_mul_inv, mul_assoc s, ← pow_sub₀ q qp.ne' lt.le, ← mul_assoc] at e
    have hh : q ≤ q ^ (m-n) := by
      simpa using pow_le_pow_right₀ hq.le (show 1 ≤ m-n by omega)
    exact False.elim (((div_lt_iff₀ qp).mp hs).not_ge
      ((mul_le_mul_of_nonneg_left hh pos.le).trans e))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
