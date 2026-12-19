module
public import RH.Bounds.PrimePowers.Balance.SectorOption

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable (F : Readout G R L)
attribute [local implicit_reducible] addRows addTaps mask masks
variable {X α β : Type} [Finite X] [Finite α] [Finite β]
    (T : Bose R L X) (M : α → Mask) (x : α → Signal R L X)
    (N : β → Mask) (y : β → Signal R L X)

variable {t : ℝ}

def bill (M : α → Mask) (t : ℝ) := ∑ᶠ i, (M i).dummy t

def measured (t : ℝ) := F.run (T.masks M x) + value G (-bill M t)

theorem Readout.last (i : α) :
    F.run (T.masks M x) =
      F.run ((T.masks (fun j : {j // j ≠ i} => M j) (fun j => x j)).mask (M i)
        (Signal.rename Sum.inl (x i))) :=
  (F.split T M x i).trans
    (commute_readout F T (fun j : {j // j ≠ i} => M j) (fun j => x j) (M i) (x i)).symm

theorem family_lower (lo : Lower F t) :
    F.run T + value G (bill M t) ≤ F.run (T.masks M x) := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ => simp only [F.nil,bill,finsum_of_isEmpty,value_zero,add_zero,le_rfl]
    | inr hα =>
      obtain ⟨i⟩ := hα
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun h => h rfl
      have rest := ih _ hlt (fun j : {j // j ≠ i} => M j) (fun j => x j) rfl
      let _ := Fintype.ofFinite α
      rw [F.last T M x i]
      refine le_trans ?_ (lo _ _ _)
      refine le_trans ?_ (add_le_add_left rest _)
      simp only [bill,finsum_eq_sum_of_fintype]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i,value_add]
      exact le_of_eq (by ac_rfl)

theorem family_upper (fee : α → ℝ)
    (hi : ∀ {Y : Type} [Finite Y] (U : Bose R L Y) {e : X → Y},
      T.Embeds U e → ∀ i, F.run (U.mask (M i) (Signal.rename e (x i))) ≤
        F.run U + value G ((M i).dummy t + fee i)) :
    F.run (T.masks M x) ≤ F.run T + value G (bill M t + ∑ᶠ i, fee i) := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ => simp only [F.nil,bill,finsum_of_isEmpty,value_zero,add_zero,le_rfl]
    | inr hα =>
      obtain ⟨i⟩ := hα
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun h => h rfl
      have rest := ih _ hlt (fun j : {j // j ≠ i} => M j) (fun j => x j) (fun j => fee j)
        (fun U _ emb j => hi U emb j) rfl
      let _ := Fintype.ofFinite α
      rw [F.last T M x i]
      refine (hi _ (T.embeds_masks _ _) i).trans ((add_le_add_left rest _).trans ?_)
      simp only [bill,finsum_eq_sum_of_fintype]
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => (M i).dummy t) i,
        Fintype.sum_eq_add_sum_subtype_ne fee i]
      simp only [value_add]
      exact le_of_eq (by ac_rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
