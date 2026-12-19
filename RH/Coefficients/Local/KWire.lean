module
public import RH.Coefficients.Local.KYoneda
public import RH.Coefficients.Family.SectorFamilyExchange
import all RH.Coefficients.Exchange.Paired
import RH.Coefficients.Masks.ProofModel
import RH.Coefficients.Bose.Universal
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel PriceDescent.Window
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    {R L X : Type} [CommRing R] [Finite L] [Finite X]

namespace LocalData.PanelPair
open Bose
variable {p : ℕ}
-- The exchange happens on top of row u, with signal -u.
def firstRow (T : Bose R L X) (A J : Pair) : Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => A)).addTap J (Signal.var (.inr ()))

def negU : Signal R L (X ⊕ Unit) := -Signal.var (.inr ())

abbrev noRows : Empty → Pair := Empty.elim

def toll (A a : Pair) (t : ℝ) : ℝ :=
  ‖a.site - A.site‖ * Real.log (1/(1 - Real.exp ((a.b-A.b)/t/‖a.site-A.site‖)))

variable (j : R →+* K) (hi : ∀ x, v (j x) ≤ 1) (T : Bose R L X)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
include hv ht
lemma wireCharge {A a : Pair} (ha : a.b < A.b) :
    (firstRow T A a).fire F j t (BoseWeight.rename Sum.inl w) =
      T.fire F j t w + value G (toll A a t) := by
  unfold toll
  rw [← fire_model_wire F j hv ht A a ha,← fire_add_model F j hv]
  simp only [BoseInsertion.lin_unit,firstRow,addTap]

-- Forget the empty block and negate its one outlet.
include hi
lemma mask_eq (A J a : Pair) :
    ((firstRow T A J).maskSide a noRows negU).fire F j t
      (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
    ((firstRow T A J).addTap a (Signal.var (.inr ()))).fire F j t
      (BoseWeight.rename Sum.inl w) := by
  let e := Equiv.sumEmpty (X ⊕ Unit) Empty
  refine fire_yoneda F hv j hi ht e ?_ ?_
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id _
  · intro Z _ V f hf
    rw [maskSide,addTap_embeds_iff,addRows_embeds_iff (hf.comp e.injective),
      addTap_embeds_iff]
    simp only [IsEmpty.forall_iff, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      negU, map_neg, Signal.rename_var, and_true]
    refine and_congr_right' ⟨fun h => ?_, fun h => h.neg⟩
    change V.Taps (-Signal.var (f (.inr ()))) a at h
    simpa only [neg_neg] using h.neg

lemma mask_low {A a : Pair} (J : Pair) (ha : a.b < A.b) :
    T.fire F j t w + value G (toll A a t) ≤
    ((firstRow T A J).maskSide a noRows negU).fire F j t
      (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  rw [mask_eq F hv j hi T ht, ← wireCharge F hv j T ht _ ha]
  apply fire_id F j hv hi ht
  rw [firstRow,addTap_embeds_iff,Signal.rename_id]
  refine ⟨(embeds_addTaps ..).trans (embeds_addTaps ..),?_⟩
  exact taps_addTaps _ _ _ ()

lemma mask_high {A a J : Pair} (hs : J.site=a.site) (hz : J.b ≤ a.b)
    (ha : a.b < A.b) :
    ((firstRow T A J).maskSide a noRows negU).fire F j t
      (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) ≤
    T.fire F j t w + value G (toll A a t) := by
  rw [mask_eq F hv j hi T ht, ← wireCharge F hv j T ht _ ha]
  apply fire_id F j hv hi ht
  have ht' : (firstRow T A a).Taps (Signal.var (.inr ())) a := taps_addTaps _ _ _ ()
  rw [addTap_embeds_iff,Signal.rename_id]
  refine ⟨?_,ht'⟩
  unfold firstRow
  rw [addTap_embeds_iff,Signal.rename_id]
  refine ⟨embeds_addTaps ..,?_⟩
  cases J
  cases a
  cases hs
  exact ht'.lower hz

variable [CharZero K] (D : LocalData R K p)

lemma exact_pair (A J B : Pair) (s : Empty → Pair) :
    ((firstRow T A J).phaseSide B s).fire F j t
      (D.phaseWeight negU (BoseWeight.rename Sum.inl w)) =
    (T.paired A J B).fire F j t (D.pairedWeight w) := by
  let e : ((X ⊕ Unit) ⊕ Unit) ≃ (X ⊕ Bool) :=
    (Equiv.sumAssoc ..).trans (.sumCongr (.refl _) Equiv.boolEquivPUnitSumPUnit.symm)
  refine fire_yoneda F hv j hi ht e ?_ ?_
  · rw [phaseWeight, pairedWeight, map_mul, BoseWeight.rename_rename, BoseWeight.rename_rename,
      D.rename_atom false ((Signal.Vanishes.var _).mul_left _)]
    simp only [negU, map_mul, map_neg, Signal.rename_var]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [phaseSide, firstRow, addTaps_embeds_iff, addRows_embeds_iff h, addTap_embeds_iff,
      addRows_embeds_iff (h.comp Sum.inl_injective), paired, addTap_embeds_iff,
      addRows_embeds_iff hf]
    simp only [Signal.rename_var, IsEmpty.forall_iff, and_true, Unique.forall_iff,
      Bool.forall_bool, and_assoc]
    exact and_congr_right' (and_congr_right' and_comm)

end LocalData.PanelPair

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
