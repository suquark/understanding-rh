module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Program.H17Closed
public import RH.Prices.Program.BitLedger
public import RH.Bounds.Reading.Pages
public import RH.Geometry.Reflection.Separation.StickRules
public import RH.Prices.Program.H17Powers

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter HeightCount GridApprox Book Schedule Tensor.Tropical.Units
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows

namespace Plan
variable {K : Subfield ℂ} [NumberField K]

open Depth LeafCut
abbrev Candidate (x : Leaf K) :=
  LeafCut.Tree ((Fin x.power → x.X) → K) × Fin (x.limit+1)

abbrev budget (x : Leaf K) := x.J

def accurate (x : Leaf K) (u : Candidate x) :=
    value u.1 = tpow x.T x.power

def treeAllowance (x : Leaf K) (v : x.s) (p : Money K) (u : Candidate x) :=
    paid v.val ((x.L.map (returnTo x.y)).pow x.power) (x.inUnits p)
      ((x.power:ℝ)*Depth.height x.current (x.inUnits p) - u.2.val*Real.log 2) u.1

lemma powered (x : Leaf K) (n : ℕ) :
    (x.current)^n = (Raw.of ((x.L.map (returnTo x.y)).pow n) (tpow x.T n)).obj := by
  let := Fintype.ofFinite x.X
  exact ((Raw.of (x.L.map (returnTo x.y)) x.T).power_obj n).symm

def factor (x : Leaf K) : Obj K Plane :=
  Obj.map (Subtype.val : x.S → Plane) (x.current ^ x.power)

lemma live_factor (x : Leaf K) : factor x ≠ 0 :=
  (Obj.map_eq_zero _ _).not.mpr (pow_ne_zero _ (mt Raw.obj_zero.mp x.live))

variable [base : PrimeBase K]
abbrev UpperTransfer (K : Type) [Field K] [NumberField K] :=
  ∀ [_rows : TensorHeight.Rows K], WireCharge.Single (ShortFit.allowedKit K)

variable (transfer : UpperTransfer K) (x : Leaf K)
  {E : Finset (Obj K Plane × ℝ)} {j : ℕ}
  (entries : ∀ z ∈ E, z.1 ≠ 0 ∧ ∃ m : ℕ, z.2 = (m:ℝ))
  (bad : ¬ Coupling.Compatible (Coupling.basic (ShortFit.allowedKit K))
    (insert (factor x,(j:ℝ)-1) E))
include transfer entries bad

set_option maxHeartbeats 600000 in
/-- Simultaneous estimate for all places. The exponent shift at each
prime is chosen before expanding any higher power. -/
theorem height (U : x.s → Candidate x)
    (eq : ∀ v, accurate x (U v)) :
    ∀ᶠ p in Coupling.basic (ShortFit.allowedKit K), Coupling.Holds E p → p (factor x) < (j:ℝ)+1 →
      (∀ v : x.s, treeAllowance x v p (U v)) →
      (∑ v, (U v).2.val) < x.limit := by
  let n := x.power
  let M := x.reserve
  let k (v : x.s) := (U v).2.val
  let row : Rows K := ⟨x.s,base⟩
  let codes := levels (K:=K) k (archBits (Charges.mass x.z) n) M
  by_cases pay : 0 < ledger codes
  · exact Eventually.of_forall fun _ _ _ _ => by_bits (K:=K) k x.space pay
  let := Fintype.ofFinite x.X
  let L := (x.L.map (returnTo x.y)).pow n
  let z := tpow x.T n
  let f : x.S → Plane := Subtype.val
  let R := (Raw.of L z).obj
  have power : x.current ^ n = R := powered x n
  have live : x.current ≠ 0 := mt Raw.obj_zero.mp x.live
  have split : factor x = Obj.map f R := by rw [←power]; rfl
  have on : R ≠ 0 := power ▸ pow_ne_zero _ live
  have hi : IntegralEntries x.T := fun i => IntegerEntry.integral ⟨x.z i,x.integer i⟩
  let w : LocalIndex K → GradedSum K (Fin n → x.X) :=
    Sum.elim (fun v => series v.val L (codes (.inl v)) (U v).1)
      (fun _ => .atom z (-((M:ℤ)+1)))
  have sum (t) : (w t).value = z := by
    cases t with
    | inl v => exact (value_series ..).trans (eq v)
    | inr => rfl
  have ok (t) : (w t).Fits t ((read codes t:ℤ):ℝ) := by
    cases t with
    | inl v => exact fits L v _ _
    | inr a =>
      let D := archBits (Charges.mass x.z) n
      change ∑ i, ‖Rows.arch K (tpow x.T n i)‖ ≤
        (2:ℝ)^(((((M:ℤ)+2+(D:ℤ)):ℤ):ℝ) + ((-((M:ℤ)+1):ℤ):ℝ))
      rw [show (((M:ℤ)+2+(D:ℤ):ℤ):ℝ) + ((-((M:ℤ)+1):ℤ):ℝ) = (↑(D+1:ℕ):ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact (arch_open x.z x.integer n (Rows.arch K)).le
  have no := (transfer (_rows:=row)).exclude entries bad f L z split on (hi.pow n)
    codes (le_of_not_gt pay) x.rate x.rate_pos w sum ok
  let Z := ShortFit.allowedKit K
  have localFee (v : x.s) := prices v.val L Z x.rate x.rate_pos M (k v)
    x.margin j (U v).1 0
  filter_upwards [no,eventually_all.mpr localFee,
    Coupling.power Z n ((Obj.map_eq_zero f _).not.mpr live)]
    with p abort asks pow high bound small
  exfalso
  apply abort high
  intro t y hy
  cases t with
  | inl v =>
    refine asks v _ (small v) ?_ y hy
    simp only [k,Nat.cast_zero,zero_mul,add_zero,sub_add_cancel]
    have up : p (factor x) / (x.rate:ℝ) * Real.log 2 ≤
        ((j:ℝ)+1)/(x.rate:ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right bound.le (Rat.cast_nonneg.mpr x.rate_pos.le)) log_pos.le
    rw [show factor x = (Obj.map f x.current)^n by rw [←map_pow];rfl,pow] at up
    simpa only [Depth.height,Desk.inUnits,mul_div_assoc,mul_assoc,n,f] using up
  | inr a =>
    change y ∈ WireTicket.quotes L x.rate (j-1) (.atom z (-((M:ℤ)+1))) 0 at hy
    have hz : z ≠ 0 := fun h => on (Raw.obj_zero.mpr h)
    rw [WireTicket.quotes,ite_eq_right hz,Finset.mem_singleton] at hy
    subst y
    change p (Obj.map f (WireTicket.entry L z 0))+1/2 ≤
      (((j:ℚ)-1-1-x.rate*(-((M:ℤ)+1):ℤ):ℚ):ℝ)
    rw [WireTicket.entry,pow_zero,mul_one,←split]
    push_cast
    have hr : 0 < (x.rate:ℝ) := Rat.cast_pos.mpr x.rate_pos
    have room : 4 ≤ (x.rate:ℝ)*M := x.margin
    linarith only [hr,room,bound]

end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows
end
