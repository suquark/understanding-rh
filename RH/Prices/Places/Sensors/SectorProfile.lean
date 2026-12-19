module
public import RH.Bounds.PrimePowers.Sector.SectorReach
public import RH.Bounds.PrimePowers.Sensors.ProductFormula
import all RH.Bounds.PrimePowers.Sensors.ProductFormula
public import RH.Geometry.Approximation.Offers
import RH.Geometry.Integration.Quote
public import RH.Bounds.PrimePowers.Sensors.Read

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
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

variable {p d t : ℝ} {a : Tent}

/-- Lowering just the head can affect the excess of the larger
branch over the row only after the prescribed cut. -/
private lemma head_bound (r : ℝ) (hd : a.ValidCut d)
    (hp : 0 ≤ p) (ht : 0 < t) :
    a.mask.dummy t ≤ (a.damp r p 0).mask.dummy t + p/d := by
  unfold Mask.dummy
  rw [← sub_le_iff_le_add']
  have F := (a.damp r p 0).mask.flat_dummyProfile
  have E := (a.mask.flat_dummyProfile.sub F).quote_add F ht
  rw [sub_add_cancel] at E
  rw [E, add_sub_cancel_right]
  refine Tent.budget ht hp hd.1 (fun P => ?_)
  rw [PL.sub_apply,sub_le_iff_le_add',dummy_formula,dummy_formula,row_damp]
  generalize P 0 = x
  rw [fee]
  split_ifs with hx
  · obtain ⟨f,g⟩ := drops (s:=a) r hp le_rfl hp x
    have h := max_le_max f g
    rw [max_add_add_right] at h
    linarith only [h]
  · have hg := g_damp (s:=a) (p:=p) (q:=0) r le_rfl (x:=x)
    rw [max_eq_right ((a.f_mono (le_of_not_gt hx)).trans
      (hd.2.2.trans (a.g_anti (le_of_not_gt hx))))]
    linarith only [hg,le_max_right ((a.damp r p 0).f x) ((a.damp r p 0).g x)]

/-- The row is fixed during the second change. Lowering the side taps
has no effect in its ball of dominance and costs at most q elsewhere. -/
lemma dummy_bound (r : ℝ) (hd : a.ValidCut d) (hp : 0 ≤ p) (ht : 0 < t)
    {ρ q : ℝ} (hρ : 0 < ρ)
    (row : ∀ P : Plane, ‖P‖ ≤ ρ → a.g (P 0) = a.row (P 0))
    (hq : 0 < q) (budget : q * (16 / ρ) ≤ p/d) :
    a.mask.dummy t ≤ (a.damp r p q).mask.dummy t + 2 * (p/d) := by
  let B := a.damp r p 0
  let C := a.damp r p q
  have G := C.mask.flat_dummyProfile
  have F := B.mask.flat_dummyProfile.sub G
  have side : quote t (B.mask.dummyProfile - C.mask.dummyProfile) ≤ q * (16/ρ) := by
    apply ArcCost.radial_cap ht F hρ hq
    · intro P inside
      unfold B C
      rw [PL.sub_apply, sub_nonpos, dummy_formula,dummy_formula,row_damp,row_damp,
        f_damp r hp, f_damp r hp]
      apply sub_le_sub _ le_rfl
      apply max_le_max le_rfl
      have b := g_undamped (s:=a) (p:=p) r (P 0)
      rw [row P inside, ← row_damp (p:=p) (q:=q) r] at b
      exact b.trans ((a.damp r p q).row_le _)
    · intro P
      unfold B C
      rw [PL.sub_apply, dummy_formula,dummy_formula,row_damp,row_damp,f_damp r hp,f_damp r hp]
      let x := P 0
      have g : B.g x ≤ C.g x + q := by
        have h := g_damp (s:=a) (p:=p) r hq.le (x:=x)
        have e := g_undamped (s:=a) (p:=p) r x
        unfold B C
        linarith only [h,e]
      have hg := max_le_max (le_add_of_nonneg_right (a:=a.f x - (max r 0 + p)) hq.le) g
      rw [max_add_add_right] at hg
      unfold x B C at hg
      linarith only [hg]
  have E := F.quote_add G ht
  rw [sub_add_cancel] at E
  change B.mask.dummy t = _ + C.mask.dummy t at E
  change a.mask.dummy t ≤ C.mask.dummy t + _
  have head : a.mask.dummy t ≤ B.mask.dummy t + p/d := head_bound r hd hp ht
  linarith only [head,side,budget,E]

end Certified.RationalRead.LocalBound.FiniteDemand
end
