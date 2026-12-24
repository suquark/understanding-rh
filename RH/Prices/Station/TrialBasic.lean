-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Station.Trial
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

lemma trial_res {x y : Obj K Plane} (h : x.Res y) :
    ∀ᶠ p in trial Z, p y ≤ p x := by
  filter_upwards [trial_ask Z (.restrict h)] with p e
  rw [ExactPrice.Test.le_ok,sub_nonpos] at e
  exact le_of_mul_le_mul_right e (log_pos (by norm_num : (1:ℝ)<2))

lemma trial_mul {x y : Obj K Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ p in trial Z, p (x*y) = p x+p y := by
  filter_upwards [trial_ask Z (.multiply hx hy)] with p e
  rw [ExactPrice.Test.eq_ok,abs_nonpos_iff,sub_eq_zero] at e
  apply mul_right_cancel₀ (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [add_mul]
  exact e

lemma trial_one : ∀ᶠ p in trial Z, p 1 = 0 := by
  filter_upwards [trial_mul Z (x:=1) (y:=1) one_ne_zero one_ne_zero] with p e
  rw [one_mul] at e
  linarith

lemma trial_pure (r : Raw K Plane) (h : r.lay.Pure r.val) :
    ∀ᶠ p in trial Z, p r.obj = 0 := by
  filter_upwards [trial_nn Z,trial_one Z,trial_res Z (Obj.Res.pure (r:=r) one_ne_zero h)]
    with p nn e a
  exact le_antisymm (a.trans_eq e) (nn _)

/-- Bracket one length. No bounds for a polygon are submitted. -/
theorem trial_wire (a b : Plane) (A : Type) [Finite A] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in trial Z, |p (Raw.edge K a b A).obj * log 2 -
      dist a b * log (Nat.card A)| ≤ ε := by
  let w := log (Nat.card A)
  have nn : 0 ≤ w := log_card_nonneg _
  let t := ε / (1+w)
  have pos : 0 < t := by unfold t; positivity
  have cost : t*w ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left one_pos.le) pos.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨q,l,h⟩ := exists_rat_btwn (sub_lt_self (dist a b) pos)
  obtain ⟨r,m,u⟩ := exists_rat_btwn (lt_add_of_pos_right (dist a b) pos)
  filter_upwards [trial_ask Z (.wire a b A q r h.le m.le)] with p e
  rw [ExactPrice.Test.holds,ExactPrice.Test.le_ok,ExactPrice.Test.le_ok] at e
  simp only [Lin.eval,Lin.eval_log,natPage] at e
  rw [abs_le]
  unfold w at cost nn
  constructor <;> linarith only [e.1,e.2,cost,mul_le_mul_of_nonneg_right l.le nn,
    mul_le_mul_of_nonneg_right u.le nn]

lemma trial_rename {I A : Type} [Fintype I] [Finite A] [Nonempty A] (f : I → Plane) :
    ∀ᶠ p in trial Z, p (Raw.label K f A).obj = p (Width.tag K (Finset.univ.image f) A) := by
  have h : Set.range (Subtype.val : ↥(Finset.univ.image f) → Plane) = Set.range f := by ext; simp
  filter_upwards [trial_res Z (Raw.label_drop (X:=A) K h.le),
    trial_res Z (Raw.label_drop (X:=A) K h.ge)] with p a b
  exact le_antisymm b a

theorem trial_carry {A X : Type} [Finite X] (L : Layout A X) (T : X → K) (live : T ≠ 0)
    (f g : A → Plane) (q : ℚ) (near : ∀ i ∈ L.supp, dist (f i) (g i) ≤ q) :
    ∀ᶠ p in trial Z, natPage p (ticket (L.map f) T) ≤ natPage p (ticket (L.map g) T)
      + (q:ℝ) * log (Nat.card X) := by
  have ln : 0 ≤ log 2 := log_nonneg (by norm_num)
  have re {x y : Obj K Plane} (_ : Obj.map id x = x) (_ : Obj.map id y = y) (r : x.Res y) :
      ∀ᶠ p in trial Z, natPage p y ≤ natPage p x :=
    (trial_res Z r).mono (fun _ h => mul_le_mul_of_nonneg_right h ln)
  have mu {x y : Obj K Plane} (_ : Obj.map id x = x) (_ : Obj.map id y = y)
      (hx : x ≠ 0) (hy : y ≠ 0) :
      ∀ᶠ p in trial Z, natPage p (x*y) = natPage p x + natPage p y := by
    filter_upwards [trial_mul Z hx hy] with p e
    simp only [natPage,e,add_mul]
  suffices ∀ᶠ p in trial Z, natPage p (ticket (L.map f) T) ≤
      natPage p (ticket (L.map g) T) + ((q:ℝ) * log (Nat.card X) +
        L.finite_supp.toFinset.card * (0:ℝ)) by simpa using this
  refine move_by_edges natPage id re mu L T live f g (fun _ => rfl) (fun _ => rfl) _ _ ?_
  intro i hi
  filter_upwards [trial_ask Z (.wire (f i) (g i) (L.Leg i) 0 q
    (by simp) (near i hi))] with p t
  rw [ExactPrice.Test.holds,ExactPrice.Test.le_ok,ExactPrice.Test.le_ok] at t
  rw [add_zero]
  simp only [Lin.eval,Lin.eval_log] at t
  exact sub_nonpos.mp t.2

end Certified.Watch
end
