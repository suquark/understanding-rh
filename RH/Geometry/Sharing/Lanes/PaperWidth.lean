module
public import RH.Geometry.Sharing.Bounds.PaperStep

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice 
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting 
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

namespace Width
open Flat.Cap
variable (A : Type) [Finite A] [Nonempty A]

variable {G : Filter (Obj K Plane → ℝ)} (r : Reading G)
include r

lemma grow {s t : Finset Plane} {m : ℕ} (h : Chain ⊤ s t m)
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ p in G, p (tag K t A) * log 2 ≤ p (tag K s A) * log 2 +
      (Flat.width t - Flat.width s) * log (Nat.card A) + δ := by
  induction h generalizing δ with
  | refl => exact Eventually.of_forall fun p => by simp [hd.le]
  | cons _ _ _ step _ ih =>
    filter_upwards [increment A r step (half_pos hd),ih (half_pos hd)] with p h l
    linarith only [h,l]

lemma alone (z : Plane) : ∀ᶠ p in G, p (tag K {z} A) = 0 := by
  let L := Layout.shared (Subtype.val : ↥({z} : Finset Plane) → Plane) A
  let w := Raw.label K (Subtype.val : ↥({z} : Finset Plane) → Plane) A
  suffices w.lay.Pure w.val by
    filter_upwards [r.res (Obj.Res.pure (r:=w) one_ne_zero this),
      r.res (Obj.Res.one (Raw.label_ne K (Subtype.val : ↥({z} : Finset Plane) → Plane) A)),
      r.toProducts.one] with p upper lower zero
    exact (le_antisymm upper lower).trans zero
  refine (L.pure_const (1:K)).congr ?_
  intro i
  have e : ∀ a b, i a = i b := fun a b => congrArg i (Subsingleton.elim a b)
  change 1 = shared _ _ K i
  rw [shared,ite_eq_left e]

lemma upper (s : Finset Plane) (hs : s.Nonempty) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in G, p (tag K s A) * log 2 ≤ Flat.width s * log (Nat.card A) + δ := by
  induction s using Finset.strongInductionOn generalizing δ with
  | _ u ih =>
    obtain ⟨z,hz,hm⟩ := Finset.exists_max_image u norm hs
    rcases (u.erase z).eq_empty_or_nonempty with he|hne
    · rw [← Finset.insert_erase hz,he,Finset.insert_empty]
      filter_upwards [alone A r z] with p hp
      rw [hp,show Flat.width {z} = 0 by simpa using Flat.Cap.width_pair z z]
      simpa using hd.le
    have add : Chain ⊤ (u.erase z) u (u.erase z).card := by
      have h := chain hne (fun y hy => hm y (Finset.mem_of_mem_erase hy))
        (F:=⊤) (fun _ _ _ => trivial) (fun _ => trivial)
      rwa [Finset.insert_erase hz] at h
    filter_upwards [ih _ (Finset.erase_ssubset hz) hne (half_pos hd),
      grow A r add (half_pos hd)] with p a b
    linarith only [a,b]

end Width

end Certified.Watch
end
