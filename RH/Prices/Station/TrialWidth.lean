module
public import RH.Prices.Station.TrialSize
public import RH.Geometry.Sharing.Lanes.PaperLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace Certified.Watch
open ExactPrice
variable {K : Type} [Field K] (Z : Kit K)
open Certified.RationalRead.LocalBound.FiniteDemand

theorem trial_cost_copies {s : Finset Plane} (hs : s.Nonempty) (A : Type) [Finite A]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in trial Z, |p (seen (View.copies s (id : A → A)) 1) * log 2 -
      Flat.width s * log (Nat.card A)| ≤ ε := by
  have eq : Finset.univ.image (Subtype.val : ↥s → Plane) = s := by ext; simp
  simpa only [seen_copies K hs A,eq,Width.tag] using
    trial_label Z (Subtype.val : ↥s → Plane) A he

theorem trial_center_copies (s : Finset Plane) (A : Type) [Finite A]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in trial Z, |p (seen (View.copies s (id : A → A)).center 1) * log 2 -
      Flat.width (insert 0 s) * log (Nat.card A)| ≤ ε := by
  have eq : (View.copies s (id : A → A)).center = View.copies (insert 0 s) id := by
    ext; simp only [View.rel_center, View.rel_copies, id_eq, Finset.mem_insert, or_imp]
    exact and_comm
  rw [eq]
  exact trial_cost_copies Z (Finset.insert_nonempty 0 s) A he

theorem trial_binary {X : Type} [Finite X] {s : Finset Plane}
    (_hs : s.Nonempty) (L : Layout Plane X) (sub : L.supp ⊆ s)
    (T U : X → K) (nz : T+U ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in trial Z, natPage p (ticket L (T+U)) ≤
      max (natPage p (ticket L T)) (natPage p (ticket L U)) + Flat.width s * log 2 + δ := by
  have rel : (sharedBit K s).Res (sharedBit K L.finite_supp.toFinset) := by
    refine Raw.label_drop K ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨i,sub (L.finite_supp.mem_toFinset.mp i.property)⟩,rfl⟩
  filter_upwards [trial_ask Z (.binary L T U nz),trial_res Z rel,
      trial_label Z (Subtype.val : ↥s → Plane) (Fin 2) hd] with p e le c
  rw [pair_iff,add_zero] at e
  rw [show Finset.univ.image (Subtype.val : ↥s → Plane) = s by ext; simp,
    Nat.card_fin,Nat.cast_ofNat] at c
  have hi : natPage p (sharedBit K s) ≤ Flat.width s * log 2 + δ :=
    sub_le_iff_le_add'.mp (abs_le.mp c).2
  have lo := mul_le_mul_of_nonneg_right le (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  exact e.trans ((add_le_add le_rfl (lo.trans hi)).trans_eq (add_assoc ..).symm)

end Certified.Watch
end
