module
public import RH.Prices.WireGrid.Second.EndStretch
public import RH.Prices.WireGrid.Second.EndData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Fix the smaller copy of the grid, its rational connection fees
and the common unit price q, before choosing any output powers. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open scoped Classical
namespace FiniteStock.Shifts.Second
open WireTicket WireGrid

variable {ι I : Type} [Fintype ι] {n : ℕ}

def contract (s : ℕ) (f : I → Plane) (x : Option I) : Plane :=
  (s:ℝ)⁻¹ • x.elim 0 f

def fixed (R : Chart ι I n) (f : I → Plane) (v : Far.End ι) : Plane :=
  cond v.2 (f (R.right v.1)) (f (R.left v.1))

def diameter (R : Chart ι I n) (f : I → Plane) (e : ι × ι) :=
  dist (f (R.left e)) (f (R.right e))

variable {X : ι → Plane} {R : Chart ι I n} {f : I → Plane} {z : Slots ι n → Plane} {lam : ℚ}

theorem connection_quotes [Fintype I] (placed : Placed X lam R f z) {b : ℕ} (hb : 0 < b)
    {ε : ℚ} (he : 0 < ε) :
    ∃ (s : ℕ) (A : Arms ι I), b < s ∧
      (∀ x v, dist (contract s f x) (fixed R f v) ≤ (s:ℝ)⁻¹*(A.rho x v:ℝ)) ∧
      (∀ e, (A.cap e:ℝ) ≤ s * diameter R f e + 4*ε) ∧
      (∀ e, (A.rho (some (R.left e)) (e,false):ℝ) + (A.rho (some (R.right e)) (e,true):ℝ)
        ≤ ((s:ℝ)-1)*diameter R f e + 2*ε) := by
  have ep : 0 < (ε:ℝ) := Rat.cast_pos.mpr he
  obtain ⟨s,hs,small⟩ := common_scale (fun x : Option I => x.elim 0 f)
    (fun e => f (R.right e)) b ep (fun e => (placed.opposite e).2)
  have sp : 0 < (s:ℝ) := Nat.cast_pos.mpr (hb.trans hs)
  have sl : 1 < (s:ℝ) := (Nat.one_le_cast.mpr hb).trans_lt (Nat.cast_lt.mpr hs)
  let cost (x : Option I) (v : Far.End ι) := (s:ℝ)*dist (contract s f x) (fixed R f v)
  let rho (x : Option I) (v : Far.End ι) := quote ε (cost x v)
  let cap (e : ι × ι) := quote ε (s * diameter R f e + 3*ε)
  have low (x v) : cost x v + (ε:ℝ)/2 ≤ (rho x v:ℝ) := (quote_bounds he _).1
  have high (x v) : (rho x v:ℝ) ≤ cost x v + ε := (quote_bounds he _).2
  have pos (x v) : 0 < rho x v := Rat.cast_pos.mp ((add_pos_of_nonneg_of_pos
    (mul_nonneg sp.le dist_nonneg) (half_pos ep)).trans_le (low x v))
  have joint (x e) : rho x (e,false) + rho x (e,true) ≤ cap e := by
    have h : cost x (e,false) + cost x (e,true) ≤ s * diameter R f e + ε := by
      dsimp only [cost,contract,fixed,diameter,Bool.cond_false,Bool.cond_true]
      rw [(placed.opposite e).1]
      exact two_links _ _ sp (placed.opposite e).2 (small x e)
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_add]
    refine le_trans ?_ (quote_bounds he _).1
    linarith only [high x (e,false),high x (e,true),h,ep]
  refine ⟨s,⟨rho,cap,pos,joint⟩,hs,?_,?_,?_⟩
  · intro x v
    exact (le_inv_mul_iff₀ sp).mpr ((le_add_of_nonneg_right (half_pos ep).le).trans (low x v))
  · intro e
    exact (quote_bounds he _).2.trans_eq (by ring)
  · intro e
    have lo := high (some (R.left e)) (e,false)
    have hi := high (some (R.right e)) (e,true)
    dsimp only [cost,contract,fixed,Option.elim_some,Bool.cond_false,Bool.cond_true] at lo hi
    rw [same_link _ sl,(placed.opposite e).1,norm_neg] at lo
    rw [same_link _ sl] at hi
    change (rho _ _:ℝ) + (rho _ _:ℝ) ≤ _
    rw [diameter,(placed.opposite e).1,across]
    linarith only [lo,hi]


variable [Nonempty ι]

private lemma bill_pos (A : Arms ι I) (R : Chart ι I n) (e : ι × ι) :
    0 < A.bill R e := by
  have h : 0 ≤ (Fintype.card (ι × ι):ℚ)-1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have c : 0 < A.cap e := lt_of_lt_of_le
    (add_pos (A.pos none (e,false)) (A.pos none (e,true))) (A.joint none e)
  exact add_pos (add_pos_of_nonneg_of_pos (mul_nonneg h c.le) (A.pos _ _)) (A.pos _ _)

/-- A half-unit of the strict diameter gap pays for all roundings.
The other half is included in the rational budget, above the sum of bills. -/
theorem choose_quotes [Fintype I] (placed : Placed X lam R f z) {b : ℕ} (hb : 0 < b) :
    ∃ (s : ℕ) (A : Arms ι I) (q : ℚ), b < s ∧ 0 < q ∧
      R.L + (∑ e, A.bill R e) < (Fintype.card (ι × ι):ℚ)*q ∧
      (∀ x v, dist (contract s f x) (fixed R f v) ≤ (s:ℝ)⁻¹*(A.rho x v:ℝ)) ∧
      (q:ℝ)/s < ∑ e, diameter R f e := by
  let a := (Fintype.card (ι × ι):ℚ)
  have ha : 0 < a := Nat.cast_pos.mpr Fintype.card_pos
  let ε := 1 / (8*a^2)
  have he : 0 < ε := by unfold ε; positivity
  have tiny : 4*(Fintype.card (ι × ι):ℝ)^2*(ε:ℝ) ≤ 1/2 := by
    have hp : (0:ℝ) < Fintype.card (ι × ι) := Nat.cast_pos.mpr Fintype.card_pos
    apply le_of_eq
    unfold ε a
    push_cast
    field_simp
    ring
  obtain ⟨s,A,hs,fit,cap,own⟩ := connection_quotes placed hb he
  let p := R.L + (∑ e, A.bill R e) + 1/2
  let q := p/a
  have hp : 0 < p := add_pos (add_pos_of_pos_of_nonneg placed.positive
    (sum_nonneg fun e _ => (bill_pos A R e).le)) (by norm_num)
  have total : (p:ℝ) < (Fintype.card (ι × ι):ℝ)*s*(∑ e, diameter R f e) := by
    have h := sum_bound (diameter R f) (fun e => (A.cap e:ℝ))
      (fun e => (A.rho (some (R.left e)) (e,false):ℝ) +
        (A.rho (some (R.right e)) (e,true):ℝ))
      (Rat.cast_pos.mpr he) tiny placed.gap cap own
    simpa only [p,Arms.bill,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,
      Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,add_assoc] using h
  refine ⟨s,A,q,hs,div_pos hp ha,?_,fit,?_⟩
  · change R.L + (∑ e, A.bill R e) < a*(p/a)
    rw [mul_div_cancel₀ _ ha.ne']
    exact lt_add_of_pos_right _ (by norm_num)
  apply (div_lt_iff₀ (Nat.cast_pos.mpr (hb.trans hs))).mpr
  rw [show (q:ℝ) = (p:ℝ)/(a:ℝ) from Rat.cast_div p a]
  apply (div_lt_iff₀ (Rat.cast_pos.mpr ha)).mpr
  refine total.trans_eq ?_
  unfold a
  push_cast
  ring

end FiniteStock.Shifts.Second
end
