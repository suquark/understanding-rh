module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Family.JBounded
public import RH.Prices.Fractions.ScaleMotion

/-! Convert the price of a finite row from bits into natural units.
The measured length stays on that same row. The two-site estimate
uses the row's own price of the binary edge. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent Window
open Filter Real ShortFit InsertRows Unfixed
open Certified.Kit.LocalSheet.Dynamic
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Intrinsic
variable {K : Type} [Field K] {G : Filter (Obj K Plane → ℝ)}
    (law : Sheet G id) (cap : InsertRows.Bounded G)

include law cap

theorem local_rows : Local G (width cap) (trivAV K) natural where
  mul x y := by
    filter_upwards [law.mul (nonZeroDivisors.ne_zero x.property)
      (nonZeroDivisors.ne_zero y.property)] with w h
    exact (congrArg (log 2 * ·) h).trans (mul_add ..)
  kernel := by
    rintro _ _ ⟨L,M,T,U,ht,hu,f,pure,_,eq⟩
    have r : (Raw.of L T).obj.Res (Raw.of M U).obj := Obj.res_obj.mpr
      ((Layout.res_iff L M T U).mpr ⟨f,pure,eq⟩)
    exact (law.res r).mono fun w h =>
      mul_le_mul_of_nonneg_left h (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  sum := by
    rintro _ _ _ _ ⟨s,_,L,sub,T,U,ht,hu,nz⟩ δ hd
    exact (binary law cap s L sub T U ht hu nz).mono fun _ h =>
      h.trans (le_add_of_nonneg_right hd.le)

theorem row_bounds : Bounds G (width cap) (trivAV K) natural where
  nn _ _ := le_max_left ..
  bounded x := by
    obtain ⟨a,upper⟩ := cap x.val
    exact ⟨log 2 * a, upper.mono fun _ h =>
      mul_le_mul_of_nonneg_left h (log_nonneg (by norm_num))⟩
  scalar c hc := by
    have pure : (1 : Obj K Plane).Res (PriceDescent.scalar Plane hc).val :=
      Obj.Res.pure one_ne_zero ((Layout.subsingle Plane Unit).pure_const c)
    filter_upwards [law.res pure,law.nonneg (PriceDescent.scalar Plane hc).val,
      law.one] with w h n e
    have zero : w (PriceDescent.scalar Plane hc).val = 0 := le_antisymm (h.trans_eq e) n
    rw [natural,zero,mul_zero,trivAV_eq_one hc,log_one]
  label s A _ _ _ _ hd := by
    obtain ⟨a⟩ := ‹Nonempty A›
    have ht : shared s A K ≠ 0 :=
      Function.ne_iff.mpr ⟨fun _ => a,by simp [shared]⟩
    filter_upwards [label_bound law cap s A hd] with w h
    rw [read_of _ ht,WithBot.coe_le_coe]
    exact h

def of_sheet (motion : Intrinsic G natural distTable) :
    Family G (trivAV K) (id : Plane → Plane) where
  val := natural
  width := width cap
  length := distTable
  exact := local_rows law cap
  bounds := row_bounds law cap
  channelNear x y A _ _ _ hd := edge_scaled law cap x y A hd
  geometry := .inr motion

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Intrinsic

namespace InsertRows.Uniform.Regular
variable {K : Type} [Field K] {G : Filter (Row K)} [G.NeBot] (h : Regular G)

include h in
theorem intrinsic : Intrinsic G Intrinsic.natural distTable where
  shift := h.shift
  self x := h.pseudo.mono fun _ e => e.self x
  double x := by
    simpa only [two_smul,length] using h.length_positive_scale x (t:=2) (by norm_num)
  bound x := by
    refine ⟨max 1 (size x),lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
    exact (h.length_nonneg x).and ((h.length_upper x).mono fun _ e => e.trans (le_max_right ..))
  convex L T ne p q t ht δ hd := by
    have pos : 0 < log 2 := log_pos (by norm_num)
    filter_upwards [h.convexWithin L T ne p q ht (div_pos hd pos)] with w e
    have a := mul_le_mul_of_nonneg_left e pos.le
    rw [mul_add,mul_div_cancel₀ _ pos.ne',mul_add,mul_left_comm (log 2) (1-_),
      mul_left_comm (log 2) t] at a
    exact a

def family : Family G (trivAV K) (id : Plane → Plane) :=
  Intrinsic.of_sheet h.laws h.bounded h.intrinsic

end InsertRows.Uniform.Regular
end
