module
public import RH.Coefficients.Net.NetPrice
public import RH.Coefficients.Masks.Read
public import RH.Bounds.PrimePowers.Transfer.RampTagsBase
import Mathlib.Tactic.Linarith
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Paper Envelope Unified Panel Score
variable {Ω : Type*} {G : Filter Ω} {R K L I X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {T : Bose R L I} {S : Finset (Seed T p)}

variable {D : LocalData R K p}

variable {α : Type} [Finite α]

structure Book (D : LocalData R K p) (T : Bose R L X) (x : α → Signal R L X)
    (M N : α → Mask) where
  J : α → Type
  [fin : ∀ i, Finite (J i)]
  H : ∀ i, J i → Mask
  n : ∀ i, J i → ℕ
  l : ∀ i, J i → PL
  e : ∀ i, J i → ℝ
  S : Finset (Seed (T.masks N x) p)
  key : ∀ i j, Receipt.With S (n i j) (Signal.rename Sum.inl (x i)) (l i j)
  pos : ∀ i j, 0 < e i j
  neg : ∀ i j, (H i j).profile 0 < 0
  gap : ∀ i j P, (H i j).profile P + e i j ≤ l i j P
  low : ∀ i j P, (H i j).profile P ≤ max 0 ((N i).profile P) + n i j * D.beta
  hit : ∀ i P, max 0 ((N i).profile P) < (M i).profile P →
    ∃ j, (M i).profile P ≤ (H i j).profile P

attribute [instance] Book.fin

def Book.account {T : Bose R L X} {x : α → Signal R L X} {M N : α → Mask}
    (q : Book D T x M N) : ℝ := (Nat.card q.S:ℝ) * ((p:ℝ)-1) * D.beta

open Activation Gain Primes

abbrev signals (T : Sensors (𝓞 ℚ) L) (v : FinPlace ℚ) (X : Type) :
    T.I → Signal v.whole L X := fun i => Signal.C (v.toWhole ∘ T.z i)

theorem prepare {v : FinPlace ℚ} [Fact v.resPrime.val.Prime]
    (E : LocalData v.whole K v.resPrime.val)
    (V : Bose v.whole L X) (T : Sensors (𝓞 ℚ) L) (Y : T.I → Tent)
    {κ : T.I → Type} [∀ i, Finite (κ i)]
    (A : ∀ i, κ i → TagRequest)
    (tags : ∀ i j, ∃ l,
      Tag V v.resPrime.val (A i j).order (signals T v X i) l ∧ (A i j).condition l)
    (cover : ∀ j, RampTags.Covered v.resPrime E.c (T.tent j) (Y j) (A j)) :
    Nonempty (Book E V (signals T v X) T.masks (fun i => (Y i).mask)) := by
  choose l cert ok using tags
  choose used H e he low gap hit using cover
  let J (i : T.I) := {j : κ i // used i j}
  let N (i : T.I) := (Y i).mask
  let w := signals T v X
  let base (i : T.I) := (0 : PL) ⊔ (N i).profile
  let U := V.masks N w
  let full (i : T.I) (j : J i) := base i ⊔ l i j.val
  have tag (i : T.I) (j : J i) :
      Tag U v.resPrime.val (A i j.val).order (Signal.rename Sum.inl (w i)) (full i j) := by
    have hx : V.Read (w i) 0 := by
      rw [← Pair.pl_zero]
      exact .tap (.center _)
    have h : U.Read (Signal.rename Sum.inl (w i)) (base i) :=
      ((V.embeds_masks N w).read hx).sup (V.read_masks N w i)
    exact (Tag.read h).sup ((V.embeds_masks N w).tag (cert i j.val))
  obtain ⟨S,key⟩ := Receipt.collectAll (fun k : Σ i, J i => tag k.1 k.2)
  refine ⟨⟨J,fun i j => (H i j.val).mask,fun i j => (A i j.val).order,full,fun i _ => e i,
    S,fun i j => key ⟨i,j⟩,fun i _ => he i,fun i j => (H i j.val).mask_neg,?_,?_,?_⟩⟩
  · intro i j P
    rw [Tent.mask_profile]
    have hx := gap i j.val j.prop _ (ok i j.val) P
    simpa only [full,base,N,PL.sup_apply,PL.zero_apply,Tent.mask_profile] using hx
  · intro i j P
    rw [Tent.mask_profile,Tent.mask_profile,
      show E.beta = E.c * dLog v.resPrime from mul_assoc ..,mul_left_comm]
    exact (low i j.val j.prop (P 0)).trans (add_le_add (le_max_right ..) le_rfl)
  · intro i P h
    simp only [Sensors.masks,Tent.mask_profile] at h
    obtain ⟨j,hj,hv⟩ := hit i (P 0) h
    exact ⟨⟨j,hj⟩,by simpa only [Sensors.masks,Tent.mask_profile] using hv⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
