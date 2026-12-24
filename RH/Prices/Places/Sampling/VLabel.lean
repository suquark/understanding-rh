-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Sampling.VTone
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (v : Track K)

variable (s : Finset Plane) (A : Type) [Finite A] [Nonempty A]

omit [Finite A] in
lemma bright (K : Subfield ℂ) : shared s A K ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact Function.ne_iff.mpr ⟨fun _ => a,by simp [shared]⟩

lemma free :
    Live.lower v.val.abv (Live.of (Layout.shared (Subtype.val : s → Plane) A)
      (shared s A K) (bright s A K)) ≤ 0 := by
  apply WithBot.coe_le_coe.mp
  rw [Live.lower_of]
  apply logSup_le
  intro x
  simp only [shared]
  split <;> simp [logBot_one,logBot_zero]

omit [Nonempty A] in
lemma base {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in plus Z, u.H (Raw.label K (Subtype.val : s → Plane) A).obj ≤
      Flat.width s * log (Nat.card A) + δ := by
  have a : Finset.univ.image (Subtype.val : s → Plane) = s := by ext; simp
  filter_upwards [(issued Z).eventually (trial_label Z (Subtype.val : s → Plane) A hd)] with p hp
  rw [a] at hp
  exact sub_le_iff_le_add'.mp (abs_le.mp hp).2

lemma ceiling_label {a : ℝ} (ha : 0 < a) (hv : v.At a) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in series Z, read (reading v a z) (Layout.shared (Subtype.val : s → Plane) A)
      (shared s A K) ≤ ↑(Flat.width s * log (Nat.card A) + δ) := by
  let x := Live.of (Layout.shared (Subtype.val : s → Plane) A) (shared s A K) (bright s A K)
  have cap := base Z s A (half_pos hd)
  rw [← forget Z,eventually_map] at cap
  filter_upwards [ceiling Z v ha hv x (half_pos hd),cap] with z h b
  rw [read_of _ (bright s A K)]
  apply WithBot.coe_le_coe.mpr
  change reading v a z x ≤ _
  change z.2.H x.val ≤ _ at b
  have k : Live.lower v.val.abv x ≤ 0 := free v s A
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos ha.le k,b]

lemma merged (n : ℕ) :
    ∀ᶠ u in plus Z, u.H (sharedBit K (s.image (stepTo n))) ≤ u.H (Obj.map (stepTo n) (sharedBit K s)) := by
  have dup : Finset.univ.image (stepTo n ∘ (Subtype.val : s → Plane)) =
      s.image (stepTo n) := by ext; simp
  filter_upwards [(issued Z).eventually (trial_rename Z (A:=Fin 2) (stepTo n ∘ (Subtype.val : s → Plane)))] with p hp
  rw [dup] at hp
  change p.h (sharedBit K _) * log 2 ≤ p.h (Obj.map (stepTo n) (Raw.label K
    (Subtype.val : s → Plane) (Fin 2)).obj) * log 2
  rw [← Raw.map_obj,Raw.map_label,hp]

lemma bit_fee {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in series Z, z.2.H (sharedBit K (s.image (stepTo z.1))) ≤ Flat.width s * log 2 + δ := by
  let x := Live.of (Layout.shared (Subtype.val : s → Plane) (Fin 2))
    (shared s (Fin 2) K) (bright s (Fin 2) K)
  have h := base Z s (Fin 2) (half_pos hd)
  rw [Nat.card_fin,← forget Z,eventually_map] at h
  norm_num at h
  have a : ∀ᶠ z in series Z,
      z.2.H (sharedBit K (s.image (stepTo z.1))) ≤ z.2.H (Obj.map (stepTo z.1) (sharedBit K s)) :=
    (level Z).mpr (Eventually.of_forall (merged Z s))
  filter_upwards [a,h,near Z x (half_pos hd)] with z h₁ h₂ h₃
  apply h₁.trans
  change z.2.H x.val ≤ _ at h₂
  change z.2.H (Obj.map (stepTo z.1) x.val) ≤ _
  linarith only [h₂,h₃]

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
