module
public import RH.Coefficients.Net.NetAdvance
import Mathlib.Tactic.Linarith
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Paper Envelope Unified Panel Score
variable {Ω : Type*} {G : Filter Ω} {R K L I X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {T : Bose R L I} {S : Finset (Seed T p)}
variable {C : Tables G R K L p}
namespace Board
variable {B : Board C S X} {V : Board C S Y} {W : Board C S Z}
variable {i : X → Y} {j : Y → Z}

namespace Bound
variable {x y : Signal R L I} {q r : Signal R L X} {a b ε δ : ℝ} {f g h : PL}

theorem mono (hx : B.Bound x q a f ε) (hf : g ≤ f) (hd : ε ≤ δ) :
    B.Bound x q a g δ :=
  ⟨hx.charge,hx.hot.mono fun P => sub_le_sub (hf P) hd,
   hx.cold.mono fun P => sub_le_sub (hf P) (add_le_add_left hd _)⟩

theorem raw (a0 : 0 ≤ a) (he : 0 ≤ ε) (hx : Soft T x f) :
    B.Bound x 0 a f ε := by
  refine ⟨payable.zero,?_,?_⟩
  · simp only [shadow,map_zero,sub_zero]
    exact (hx.rename (B.in_table 1 0)).lower he
  · simp only [shadow,map_zero,sub_zero]
    exact (hx.rename (B.in_table 0 C.D.beta)).lower (add_nonneg he a0)

/-- Every table already has x-U-Z as a power and Z as a row.
No induction hypothesis on the new rows is needed. -/
private theorem residual (B : Board C S X) (hp : 0 < p) (i : S) (d b : ℝ) :
    (B.table d b).Read (B.shadow (Signal.C i.val.x) (Signal.var (B.U i)))
      (i.val.profile - PL.const b) := by
  have tap : (B.table d b).Taps (Signal.rename Sum.inl (B.z i) - Signal.var (.inr i))
      (Score.shift (-b) (i.val.A.rescale p)) :=
    Taps.tap (T:=B.table d b) (Sum.inr i)
  have tail : (B.table d b).Taps (Signal.var (.inr i)) (Score.shift (-b) (i.val.B.rescale p)) :=
    Taps.row (T:=B.table d b) (Sum.inr i)
  have r := (Read.tap tap).add (Read.tap tail)
  rw [sub_add_cancel,z,map_sub,Signal.rename_C] at r
  rw [shadow,Signal.rename_C]
  have le (a : Pair) (h : i.val.A.pl ⊓ i.val.B.pl ≤ a.pl) :
      i.val.profile - PL.const b ≤ (Score.shift (-b) (a.rescale p)).pl := by
    have eq : (Pair.mk 0 (-b)).pl = -PL.const b := by ext; simp
    rw [show Score.shift (-b) (a.rescale p) = a.rescale p + ⟨0,-b⟩ by ext <;> simp,
      Pair.pl_add,eq,a.pl_rescale (Nat.cast_pos.mpr hp).ne',sub_eq_add_neg]
    exact add_le_add (PL.rescale_mono _ (Nat.cast_nonneg _) h) le_rfl
  exact r.mono (le_inf (le _ inf_le_left) (le _ inf_le_right))

theorem initial (hp : 0 < p) (i : S) (he : 0 ≤ ε) :
    B.Bound (Signal.C i.val.x) (Signal.var (B.U i)) C.D.beta i.val.profile ε := by
  refine ⟨payable.var _ (B.pin i),?_,?_⟩
  · exact .read ((residual B hp i 1 0).mono fun _ => sub_le_sub le_rfl he)
  · exact .read ((residual B hp i 0 C.D.beta).mono fun _ =>
      sub_le_sub le_rfl (le_add_of_nonneg_left he))

theorem add (hx : B.Bound x q a f ε) (hy : B.Bound y r a g ε) :
    B.Bound (x+y) (q+r) a (f ⊓ g) ε := by
  have eq : B.shadow (x+y) (q+r) = B.shadow x q + B.shadow y r := by
    simp only [shadow,map_add,add_sub_add_comm]
  refine ⟨hx.charge.add C.hs.ultra hy.charge,?_,?_⟩
  · rw [eq]
    refine (hx.hot.add hy.hot).mono fun P => ?_
    simp [PL.inf_apply,PL.sub_apply,min_sub_sub_right]
  · rw [eq]
    refine (hx.cold.add hy.cold).mono fun P => ?_
    simp [PL.inf_apply,PL.sub_apply,min_sub_sub_right]

theorem smul (hx : B.Bound x q a f ε) (c : R) :
    B.Bound (c • x) (c • q) a f ε := by
  refine ⟨hx.charge.smul C.hs c,?_,?_⟩
  · simpa only [shadow,map_smul,smul_sub] using hx.hot.smul c
  · simpa only [shadow,map_smul,smul_sub] using hx.cold.smul c

theorem multiply [Finite I] (hx : B.Bound x q a f ε) (hy : Soft T y g)
    (split : ∀ P Q, h (P+Q) ≤ f P + g Q) :
    B.Bound (x*y) (q*B.lift y) a h ε := by
  have eq : B.shadow (x*y) (q*B.lift y) = B.shadow x q * Signal.rename B.inc y := by
    simp only [shadow,map_mul,sub_mul,lift,inc,Signal.rename_rename]
  refine ⟨by simpa only [add_zero] using hx.charge.mul C.hs.ultra (B.zero_pay y),?_,?_⟩
  · rw [eq]
    refine hx.hot.mul (hy.rename (B.in_table 1 0)) fun P Q => ?_
    simp only [PL.sub_apply,PL.const_apply]
    linarith only [split P Q]
  · rw [eq]
    refine hx.cold.mul (hy.rename (B.in_table 0 C.D.beta)) fun P Q => ?_
    simp only [PL.sub_apply,PL.const_apply]
    linarith only [split P Q]

/-- Keep both ordinary reads. For the second representative r,
the error and y are both readable on k, hence so is r.
These are the two terms of xy − qr = x(y − r) + (x − q)r. -/
private theorem combine {U : Bose R L X} {x y q r : Signal R L X}
    {w k : PL} (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hx : Soft U (x-q) (f - PL.const ε))
    (hy : Soft U (y-r) ((g ⊔ k) - PL.const δ))
    (wx : Soft U x w) (zy : Soft U y k)
    (left : ∀ P Q, h (P+Q) ≤ f P + k Q)
    (right : ∀ P Q, h (P+Q) ≤ w P + g Q) :
    Soft U (x*y-q*r) (h - PL.const (ε+δ)) := by
  have hr : Soft U r (k - PL.const δ) := by
    have rr := zy.sub hy
    rw [sub_sub_cancel] at rr
    refine rr.mono (le_inf (fun _ => sub_le_self _ hd) ?_)
    exact fun P => sub_le_sub (le_max_right ..) le_rfl
  have a : Soft U (x*(y-r)) (h - PL.const (ε+δ)) := by
    refine wx.mul hy fun P Q => ?_
    simp only [PL.sub_apply,PL.const_apply,PL.sup_apply]
    linarith only [right P Q,le_max_left (g Q) (k Q),he]
  have b : Soft U ((x-q)*r) (h - PL.const (ε+δ)) := by
    refine hx.mul hr fun P Q => ?_
    simp only [PL.sub_apply,PL.const_apply]
    linarith only [left P Q]
  rw [show x*y-q*r = x*(y-r)+(x-q)*r by ring]
  exact (a.add b).mono (le_inf le_rfl le_rfl)

theorem joint {w k : PL}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hx : B.Bound x q a f ε) (hy : B.Bound y r b (g ⊔ k) δ)
    (wx : Soft T x w) (zy : Soft T y k)
    (left : ∀ P Q, h (P+Q) ≤ f P + k Q)
    (right : ∀ P Q, h (P+Q) ≤ w P + g Q) :
    B.Bound (x*y) (q*r) (a+b) h (ε+δ) := by
  refine ⟨hx.charge.mul C.hs.ultra hy.charge,?_,?_⟩
  · simpa only [shadow,map_mul] using
      combine hd he hx.hot hy.hot (wx.rename (B.in_table 1 0))
        (zy.rename (B.in_table 1 0)) left right
  · rw [add_add_add_comm ε δ a b]
    simpa only [shadow,map_mul] using
      combine (add_nonneg hd hb) (add_nonneg he ha) hx.cold hy.cold
        (wx.rename (B.in_table 0 C.D.beta)) (zy.rename (B.in_table 0 C.D.beta)) left right

end Bound
end Board
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
