module
-- Modified for the binary proof of ordinary RH. See NOTICE and inventory/draft-changes.tsv.
public import RH.Bounds.PrimePowers.Balance.SectorRelay
public import RH.Bounds.PrimePowers.Sensors.ProductFormula
import all RH.Bounds.PrimePowers.Sensors.ProductFormula
public import RH.Geometry.Approximation.Offers
import RH.Geometry.Integration.Quote
public import RH.Bounds.PrimePowers.Sensors.Read

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open NumberField Activation Graded
variable [PrimeBase K] (Z : Kit K)
variable {L : Type} [Fintype L]
variable (i : ℚ →+* K) {s : Finset Nat.Primes}
variable (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open Tent

variable {p q d t : ℝ} {a : Tent}

/-- Before d the old reference integrand vanishes. To the right, both
branches move by at most p after the common shift of the row. -/
lemma dummy_bound (r : ℝ) (hd : 0 < d ∧ a.f d ≤ a.g d)
    (row : ∀ x, x ≤ d → a.g x = a.row x)
    (hp : 0 ≤ p) (ht : 0 < t) (hq : 0 ≤ q) (small : q ≤ p) :
    a.mask.dummy t ≤ (a.damp r p q).mask.dummy t + p/d := by
  unfold Mask.dummy
  rw [← sub_le_iff_le_add']
  have F := (a.damp r p q).mask.flat_dummyProfile
  have E := (a.mask.flat_dummyProfile.sub F).quote_add F ht
  rw [sub_add_cancel] at E
  rw [E, add_sub_cancel_right]
  refine Tent.budget ht hp hd.1 fun P => ?_
  rw [PL.sub_apply, dummy_formula, dummy_formula, row_damp, fee]
  split_ifs with hx
  · obtain ⟨f,g⟩ := drops (s:=a) r hp hq small (P 0)
    have h := max_le_max f g
    rw [max_add_add_right] at h
    linarith only [h]
  · have le := le_of_not_gt hx
    rw [max_eq_right ((a.f_mono le).trans (hd.2.trans (a.g_anti le))), row _ le]
    have h := (a.damp r p q).row_le (P 0)
    rw [row_damp] at h
    exact sub_nonpos.mpr ((sub_self _).le.trans (sub_nonneg.mpr (h.trans (le_max_right ..))))

end Certified.RationalRead.LocalBound.FiniteDemand
end
