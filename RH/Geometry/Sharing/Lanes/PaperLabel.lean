module
public import RH.Geometry.Sharing.Lanes.PaperWidth
import all RH.Prices.Joint.Relay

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

/-- Extend both ends of a very long segment. Its width already accounts
for all but an arbitrarily small part of the width of the enlarged set. -/
lemma lower (s : Finset Plane) (hs : s.Nonempty) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in G, Flat.width s * log (Nat.card A) ≤ p (tag K s A) * log 2 + δ := by
  let w := log (Nat.card A)
  have nn : 0 ≤ w := log_nonneg (by exact_mod_cast (Nat.card_pos (α:=A)))
  let ε := (δ/2)/(1+w)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1+w) = δ/2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z,sz,hz,hu⟩ := Envelope.two_ends ⊤ hs he
  let t := insert z s
  let u := insert (-z) t
  have c₁ : Chain ⊤ s t s.card := chain hs (fun x hx => (hz x hx).le) (fun _ _ _ => trivial) sz
  have c₂ : Chain ⊤ t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_ (fun _ _ _ => trivial) (fun _ => trivial)
    intro x hx
    rw [norm_neg]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    exact (hz x hx).le
  have take : (tag K u A).Res (Raw.edge K (-z) z A).obj := by
    rw [Raw.edge_label]
    refine Raw.label_drop K ?_
    rintro _ ⟨i,rfl⟩
    cases i
    · exact ⟨⟨-z,Finset.mem_insert_self ..⟩,rfl⟩
    · exact ⟨⟨z,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩,rfl⟩
  filter_upwards [grow A r c₁ (half_pos (half_pos hd)),grow A r c₂ (half_pos (half_pos hd)),
    r.res take,r.edge (-z) z A he] with p a b c d
  have h := mul_le_mul_of_nonneg_right c (show 0 ≤ log 2 by positivity)
  change Flat.width u ≤ dist (-z) z + ε at hu
  unfold w at hm nn
  linarith only [a,b,h,d,mul_le_mul_of_nonneg_right hu nn,hm]

omit r
omit [Nonempty A] in
lemma blank {I : Type} [Finite I] (f : I → Plane) (h : ∀ l : I → A, ∀ i j, l i = l j) :
    ∀ᶠ p in trial Z, p (Raw.label K f A).obj = 0 := by
  refine trial_pure Z (Raw.label K f A) ?_
  refine ((Layout.shared f A).pure_const (1:K)).congr ?_
  intro l
  change 1 = shared _ _ K l
  rw [shared,ite_eq_left (h l)]
end Width

theorem trial_label {I : Type} [Fintype I] (f : I → Plane) (A : Type) [Finite A]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in trial Z, |p (Raw.label K f A).obj * log 2 -
      Flat.width (Finset.univ.image f) * log (Nat.card A)| ≤ ε := by
  rcases isEmpty_or_nonempty I with empty|full
  · filter_upwards [Width.blank Z A f (fun _ i => isEmptyElim i)] with p e
    simpa [e,Flat.Cap.empty_width] using he.le
  rcases isEmpty_or_nonempty A with empty|live
  · filter_upwards [Width.blank Z A f (fun l i => isEmptyElim (l i))] with p e
    simpa [e] using he.le
  have ne := Finset.univ_nonempty.image f
  filter_upwards [Width.upper A (Width.trial_reading Z) _ ne he,Width.lower A (Width.trial_reading Z) _ ne he,trial_rename Z (A:=A) f]
    with p hi lo eq
  rw [eq,abs_le]
  constructor <;> linarith only [hi,lo]

end Certified.Watch
end
