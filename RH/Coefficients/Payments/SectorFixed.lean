module
public import RH.Coefficients.Payments.SectorSheets
public import RH.Bounds.PrimePowers.Balance.SectorBack
public import RH.Coefficients.Phase.Basic
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

open Pressure.Exchange Activation Gain Primes
variable {B : Type} [Field B] {v : FinPlace ℚ} [Fact v.resPrime.val.Prime]
    (D : LocalData v.whole B v.resPrime.val)
    {X : Type} [Finite X] (U : Bose v.whole L X)
    (T : Sensors (𝓞 ℚ) L) (Y : T.I → Tent)

abbrev Signals (T : Sensors (𝓞 ℚ) L) (v : FinPlace ℚ) (X : Type) : T.I → Signal v.whole L X :=
  fun i => Signal.C (v.toWhole ∘ T.z i)

abbrev Plans :=
  ∀ j, LocalData.Sheet D U (Signals T v X j) (T.masks j).profile (Y j).mask.profile

omit [Finite X] in
/-- Once the tentative profiles are fixed, use one tag and its stated
margin per sensor. This list has no dependence on the temperature,
a requested degree, or an extension of the price. -/
theorem fixed_plans (A : T.I → TagRequest) (d : T.I → ℝ)
    (tags : ∀ j, (A j).order ≤ v.resPrime.val ∧
      ∃ l, U.Tag v.resPrime.val (A j).order (Signals T v X j) l ∧ (A j).condition l)
    (cut : ∀ j, (T.tent j).ValidCut (d j))
    (cover : ∀ j, Covered v.resPrime D.c (T.tent j) (Y j) (A j)) :
    Nonempty (Plans D U T Y) := by
  have plan (i : T.I) :
      Nonempty (LocalData.Sheet D U (Signals T v X i) (T.masks i).profile (Y i).mask.profile) := by
    obtain ⟨hs,l,h,ok⟩ := tags i
    obtain ⟨fee,receipt⟩ := h
    let f := (T.masks i).profile
    let g := (Y i).mask.profile
    let δ := (A i).margin
    obtain ⟨rows,tests⟩ := SimpleMask.tests (f ⊓ (l - .const δ))
    have box (P : Plane) (hp : 0 < f P) : d i < P 0 ∧ f P ≤ (T.tent i).row.b := by
      simp only [f,Sensors.masks,Tent.mask_profile] at hp ⊢
      exact ⟨lt_of_not_ge (fun h' => hp.not_ge ((cut i).nonpos h')),(T.tent i).W_le _⟩
    have paid (P : Plane) (hp : max 0 (g P) < f P) :
        f P ≤ max 0 (g P) + (A i).order * D.beta ∧ f P + δ ≤ l P := by
      simp only [f,g,Sensors.masks,Tent.mask_profile] at hp ⊢
      obtain ⟨hl,hg⟩ := (cover i).2 _ hp
      refine ⟨?_,hg _ ok⟩
      rw [show D.beta = D.c * dLog v.resPrime from mul_assoc ..,mul_left_comm]
      exact hl
    exact LocalData.make_sheet (cut i).1 box hs (cover i).1 receipt paid rows tests
  exact ⟨fun i => Classical.choice (plan i)⟩

omit [Fact v.resPrime.val.Prime] in
lemma ready_fee (B₀ : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h : (D.c * B₀ / a)^2 ≤ t) :
    D.unitCost t * B₀ ≤ a := by
  rw [LocalData.unitCost,div_mul_eq_mul_div,div_le_iff₀ (Real.sqrt_pos.mpr ht),mul_comm a]
  exact (div_le_iff₀ ha).mp (Real.le_sqrt_of_sq_le h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
