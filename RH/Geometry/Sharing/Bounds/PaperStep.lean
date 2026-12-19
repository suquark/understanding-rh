module
public import RH.Geometry.Sharing.Models.PaperTriangle

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice 
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting 
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

namespace Width
open Flat.Cap SquareCopy
variable (A : Type) [Finite A] [Nonempty A]

theorem trial_reading : Reading (trial Z) where
  res := trial_res Z
  mul := trial_mul Z
  wire a b U _ _ _ hd := trial_wire Z a b U hd

variable {G : Filter (Obj K Plane → ℝ)} (readings : Reading G)
include readings

lemma increment {s t : Finset Plane} {a b c : Plane} (step : Step s t a b c)
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ p in G, p (tag K t A) * log 2 ≤ p (tag K s A) * log 2 +
      (Flat.width t - Flat.width s)*log (Nat.card A) + δ := by
  let l : Bool → Plane := fun i => if i then b else a
  let r : Unit → Plane := fun _ => c
  let z : s := ⟨a,step.left⟩
  let x (j : s → A) := j z
  let L := Layout.shared (Subtype.val : s → Plane) A
  have localRead (i : Bool) (j u : s → A) (hj : shared s A K j ≠ 0)
      (hu : shared s A K u ≠ 0) (eq : L.rel (l i) j u) : x j = x u := by
    have q : ∀ f g, j f = j g := by by_contra h; exact hj (ite_eq_right h)
    have w : ∀ f g, u f = u g := by by_contra h; exact hu (ite_eq_right h)
    let y : s := ⟨_,show l i ∈ s from by cases i; exact step.left; exact step.right⟩
    exact (q z y).trans ((eq y rfl).trans (w y z))
  have src : Set.range (Sum.elim l r) ⊆ Set.range ![a,b,c] := by
    rintro _ ⟨(_ | q),rfl⟩
    · rename_i i
      cases i
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  have reach : (Direct.attached L (shared s A K) x r).obj.Res (tag K t A) := by
    rw [show (Direct.attached L (shared s A K) x r).obj = _ from
      attach_shared K (Subtype.val : s → Plane) r z A]
    refine Raw.label_drop K ?_
    rintro _ ⟨i,rfl⟩
    rcases Finset.mem_insert.mp (step.sub i.property) with hi|hi
    · exact ⟨.inr (),hi.symm⟩
    · exact ⟨.inl ⟨_,hi⟩,rfl⟩
  have cheap (I : Type) [Finite I] [Nonempty I] {η : ℝ} (pos : 0 < η) :
      ∀ᶠ p in G, p (Raw.label K (Sum.elim l r) I).obj * log 2 ≤
        perim3 a b c * log (Nat.card I) + η := by
    filter_upwards [readings.res (Raw.label_drop K (X:=I) src),
      readings.triangle ![a,b,c] I pos] with p le cost
    exact (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ log 2)).trans cost
  have floor {η : ℝ} (pos : 0 < η) :
      ∀ᶠ p in G, -η ≤ p (Raw.label K l A).obj * log 2 - dist a b * log (Nat.card A) := by
    simpa only [Raw.edge_label,l] using readings.edge a b A pos
  have nz : shared s A K ≠ 0 :=
    Raw.obj_ne.mp (Raw.label_ne K (Subtype.val : s → Plane) A)
  have grow := Direct.increment readings.toProducts L (shared s A K) x l r nz
    localRead (by unfold perim3; positivity : 0 ≤ perim3 a b c) (out:=dist a b)
    (fun I _ _ _ h => cheap I h) (fun h => floor h) hd
  rw [step.exact_gain]
  filter_upwards [readings.res reach,grow] with p le bound
  exact (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ log 2)).trans bound

end Width

end Certified.Watch
end
