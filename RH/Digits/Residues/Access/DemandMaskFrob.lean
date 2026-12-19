module
public import RH.Digits.Residues.Access.DemandFrob
public import RH.Bounds.PrimePowers.Readout.Read
public import RH.Bounds.PrimePowers.Readout.Change

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor
open Finset Graded Panel Bose
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v₀ : AbsoluteValue K ℝ} (P : Family G v₀ (id : Plane → Plane))
  (hv : IsNonarchimedean v₀)

open BoseMeasure

def TapPaid {k : Type} [CommRing k] (φ : k →+* K) (t : ℝ) (L : Type) [Finite L] : Prop :=
  ∀ {X : Type} [Finite X] (T : Bose k L X) (a : OAI.NumberTheory.ExtendedRiemannHypothesis.Pair)
    {z : L → k} {g : PL}, T.Read (Signal.C z) g → a.b < g 0 →
      P.bose φ t (T.addTap a (Signal.C z)) 1 ≤ P.bose φ t T 1 + value G (quote t (a.pl - g)⁺)

variable {q : ℕ} [Fact q.Prime] {L α : Type} [Finite L] [Nonempty L] [Finite α]
include hv in
theorem mask_frob (φ : ZMod q →+* K) (small : ∀ x, v₀ (φ x) ≤ 1)
    {t : ℝ} (ht : 0 < t)
    {V : View Plane L} {M : α → Mask} {x : α → L → ZMod q}
    (hM : ∀ i, (M i).profile 0 < 0)
    {z : L → ZMod q} {ι : Type} [Finite ι] [Nonempty ι]
    (a : ι → α) (same : ∀ i, x (a i) = z)
    {A : ℝ} (hA : 0 < A) {v : Plane}
    (h : FrobCover q (finSup fun i => (M (a i)).profile : PL) v A)
    (pay : TapPaid P φ t L) :
    P.bose φ t ((V ⊔ View.copy v z).maskBose M x) 1 ≤ P.bose φ t (V.maskBose M x) 1 +
      value G (A * q / t) := by
  let := Fintype.ofFinite α
  let f : PL := finSup fun i => (M (a i)).profile
  have hz : (V.maskBose M x).Read (Signal.C z) f := by
    refine .finSup fun i => ?_
    simpa only [same i] using V.read_maskBose M x (a i)
  have hf0 : f 0 < 0 := by
    obtain ⟨i,hi⟩ := exists_eq_finSup (fun i => (M (a i)).profile 0)
    simpa only [f, PL.finSup_apply] using hi.ge.trans_lt (hM (a i))
  have hf := P.local_frob hv φ small (V.maskBose M x) ht 1 hz hf0 hA h
    Finset.univ (fun _ => Finset.mem_univ _) (fun a => pay _ a)
  rw [Finset.card_univ,ZMod.card] at hf
  exact hf

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
