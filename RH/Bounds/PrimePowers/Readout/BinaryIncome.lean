import RH.Bounds.PrimePowers.Readout.WireCost
import RH.Bounds.PrimePowers.Readout.BinaryIntervals
import RH.Bounds.PrimePowers.Readout.Generation

/-! The two generating indices pay for the mask and its diagonal.
Deduct the retained wire at R at the very same scale. -/
noncomputable section
open Real
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open BoseMeasure (potential)
open UniformDigits.BinomialRead.Wire Activation
open scoped Classical RealInnerProductSpace
namespace UniformDigits.BinomialRead.Intervals

def wedge (a b : ℝ) : Pair := ⟨a • axis, -b⟩

theorem price_wedge {t d b : ℝ} (hd : 0 < d) :
    wireQuote t (wedge d b) = Wire.wire t d b := by
  simp [wireQuote,Wire.wire,potential,wedge,norm_smul,Real.norm_eq_abs,abs_of_pos hd,
    one_div,log_inv,neg_div,div_right_comm]

variable (A : Intervals)

def credit (t : ℝ) (i : A.Key) :=
  Wire.wire t (2*A.h) (A.h*A.l i+A.h*A.R i) - kept t A.h (A.R i)

def gap (t : ℝ) := ∑ i, A.credit t i

def excess := (A.B.card : ℝ)*(2*A.v^2/A.h)
def price := (A.e:ℝ) * (log 2 * A.V)

lemma lengths :
    ∑ i : A.Key, (log (A.R i)-log (A.l i)) = A.e * log 2 := by
  have s : ∑ i : A.Key, (log i.val.2-log i.val.1) = log 2 := by
    rw [←A.full.length]
    exact Finset.sum_attach _ (fun k : ℝ × ℝ => log k.2-log k.1)
  by_cases e : A.e=1
  · simpa [R,l,e] using s
  have mul (i : A.Key) : log (A.R i)-log (A.l i) =
      A.e*(log i.val.2-log i.val.1) := by
    have h := A.left i
    rw [A.joined e i, A.wide e _ i.property]
    rw [log_mul (by positivity) h.ne',log_pow, log_mul (by norm_num : (2:ℝ) ≠ 0) (A.B.pos _ i.property).ne']
    simp [l]
  rw [Finset.sum_congr rfl (fun i _ => mul i), ←Finset.mul_sum, s]

def fee (t : ℝ) (i : A.Key) :=
  A.V*(log (A.R i)-log (A.l i)) - A.credit t i + 2*A.v^2/A.h

lemma single {t : ℝ} (ht : 0 < t) (i : A.Key) :
    let a := ((A.tent 0 i).head ()).pair
    let b := (A.tent 0 i).row.pair
    wireQuote t a + wireQuote t (-b) ≤ (A.tent 0 i).mask.dummy t + A.fee t i := by
  intro a b
  have w : SingleWire (A.tent 0 i).mask a b :=
    ⟨⟨inferInstanceAs (Unique Unit)⟩,fun _ => rfl,fun _ => rfl,fun _ => inferInstanceAs (IsEmpty Empty)⟩
  have hw : 0 < A.h-A.v := by linarith only [A.pos,A.steep]
  have h1 : a = wedge A.V (A.h*A.l i) := by
    change wedge A.V (A.h*A.a 0 i) = _
    rw [a_zero]
  have h2 : -b = wedge (A.h-A.v) (A.h*A.R i) := by
    refine Pair.ext ?_ rfl
    change -(A.U • axis) = (A.h-A.v) • axis
    rw [←neg_smul,U,neg_sub]
  have h3 : a-b = wedge (2*A.h) (A.h*A.l i + A.h*A.R i) := by
    rw [sub_eq_add_neg,h1,h2]
    refine Pair.ext ?_ ?_
    · change A.V • axis + (A.h-A.v) • axis = (2*A.h) • axis
      rw [←add_smul,V,show A.v+A.h+(A.h-A.v)=2*A.h by ring]
    change -(A.h*A.l i) + -(A.h*A.R i) = -(A.h*A.l i + A.h*A.R i)
    ring
  rw [w.reference ht,h3,h1,h2,price_wedge A.Vpos,price_wedge hw,
    price_wedge (mul_pos two_pos A.hpos),fee,credit]
  have H := auxiliary ht A.pos.le (show A.v < A.h from sub_pos.mp hw) (A.left i) (A.width i).le
  rw [log_div (A.right i).ne' (A.left i).ne'] at H
  unfold V
  rw [add_comm A.v A.h]
  linarith only [H]

theorem cost (t : ℝ) : ∑ i, A.fee t i = A.price - A.gap t + A.excess := by
  unfold fee
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,A.lengths,
      Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
      show A.V*(A.e*log 2) = A.price by unfold price;ring]
  rfl
end UniformDigits.BinomialRead.Intervals
end
