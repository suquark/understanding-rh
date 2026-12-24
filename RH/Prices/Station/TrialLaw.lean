-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Station.TrialRule
public import RH.Bounds.Demand.RatedScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace Certified.Watch
open ExactPrice
variable {K : Type} [Field K] (Z : Kit K)
open Certified.RationalRead.LocalBound.FiniteDemand

lemma log_card_nonneg (m : ℕ) : 0 ≤ log (m:ℝ) := by
  cases m with
  | zero => simp
  | succ n => exact log_nonneg (by exact_mod_cast Nat.succ_pos n)

theorem Recipe.certify {t : ExactPrice.Test (Obj K Plane)} (o : Recipe t)
    (δ : ℝ) (hd : 0 < δ) : ∀ᶠ p in paper Z, t.holds δ (natPage p) := by
  have ln : 0 < log 2 := log_pos (by norm_num)
  cases o with
  | restrict h =>
    filter_upwards [paper_res Z h] with p hp
    exact (ExactPrice.Test.le_ok ..).mpr ((sub_nonpos.mpr
      (mul_le_mul_of_nonneg_right hp ln.le)).trans hd.le)
  | multiply hx hy =>
    filter_upwards [paper_mul Z hx hy] with p hp
    rw [ExactPrice.Test.eq_ok]
    simpa only [Lin.eval,natPage,hp,add_mul,sub_self,abs_zero] using hd.le
  | @linear J _ x f g a b ha hb hs =>
    filter_upwards [paper_linear Z x f g (a:=(a:ℝ)) (b:=(b:ℝ))
      (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hs) (div_pos hd ln)] with p hp
    rw [ExactPrice.Test.le_ok]
    simp only [Lin.eval,natPage]
    have hh := mul_le_mul_of_nonneg_right hp ln.le
    rw [add_mul,add_mul,div_mul_cancel₀ _ ln.ne',mul_assoc,mul_assoc] at hh
    linarith only [hh]
  | wire a b A q r l h =>
    have ok : ∀ᶠ p in paper Z, |p (Raw.edge K a b A).obj * log 2 -
        dist a b * log (Nat.card A)| ≤ δ := by
      rcases isEmpty_or_nonempty A with empty|full
      · have hz : (Raw.edge K a b A).obj = 0 := Raw.obj_zero.mpr (funext fun i => isEmptyElim i.1)
        filter_upwards [paper_zero Z] with p e
        simpa [hz,e] using hd.le
      exact paper_edge Z a b A hd
    filter_upwards [ok] with p hp
    simp only [ExactPrice.Test.holds,ExactPrice.Test.le_ok,Lin.eval,Lin.eval_log,natPage]
    have c := log_card_nonneg (Nat.card A)
    exact ⟨by linarith only [(abs_le.mp hp).1,mul_le_mul_of_nonneg_right l c],
      by linarith only [(abs_le.mp hp).2,mul_le_mul_of_nonneg_right h c]⟩
  | binary L T U nz =>
    let a (j : Bool) := cond j T U
    let s := L.finite_supp.toFinset
    have e : (∑ j, a j) = T+U := by simp [a]
    have sub : L.supp ⊆ s := fun _ h => L.finite_supp.mem_toFinset.mpr h
    filter_upwards [Width.binary Z L sub a (by rwa [e])] with p ⟨j,_,hp⟩
    have fee : Width.tag K s Bool = sharedBit K s :=
      (Raw.binary_label K (Subtype.val : s → Plane)).symm
    rw [e,fee] at hp
    rw [pair_iff]
    have cap : natPage p (ticket L (a j)) ≤ max (natPage p (ticket L T)) (natPage p (ticket L U)) :=
      by cases j; exact le_max_right ..; exact le_max_left ..
    have he := mul_le_mul_of_nonneg_right hp ln.le
    rw [add_mul] at he
    exact he.trans ((add_le_add cap le_rfl).trans (le_add_of_nonneg_right hd.le))

end Certified.Watch
end
