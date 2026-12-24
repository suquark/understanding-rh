-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Program.H17Descent
public import RH.Prices.Program.H17Depth

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

open Ledger.Docket.HeightRows
variable {Z : Kit K} {h : ℝ} (x : Leaf K) {L : Obj K x.S → ℕ} (F : Finset (Obj K x.S))

/-- All the global columns stay on the same sites. We divide by the local
unit only inside the price calculation. -/
lemma height_units (d : Desk K) (i : Obj K d.S) (p : Money K) :
    height i (d.inUnits p) = height i p / (d.rate:ℝ) := by
  rw [height,height,Desk.inUnits,div_mul_eq_mul_div]

lemma root_height (p : Money K) :
    height (x.current) p = p (Raw.of x.L x.T).obj * log 2 := by
  rw [height,Desk.current,← Raw.map_obj]
  change p (Raw.of ((x.L.map (returnTo x.y)).map Subtype.val) x.T).obj * _ = _
  rw [x.fixed x.cover]

/-- Allow a deficit of k bits in the block of copies and 3h per copy. -/
def due (k : ℕ) (h : ℝ) :=
  (k:ℝ) * log 2 / (x.power:ℝ) + 3*h

def openRow (Z : Kit K) (ops : Finset (Instruction Z x.S)) (v : x.s) (k : ℕ) (h : ℝ) (p : Money K) :=
  ∃ j, Valid Z v.val F ops p (quoteAt v.val h j) h ∧
    height (x.current) p - due x k h ≤ quoteAt v.val h j x.current

lemma units_le (Z : Kit K) : Filter.map x.inUnits (paper Z) ≤ inCurrency Z := by
  unfold Desk.inUnits inCurrency
  let f : {q : ℚ // 0 < q} → Filter (Money K) := fun a =>
    Filter.map (fun p i => p i / (a.val : ℝ)) (paper Z)
  exact le_iSup f ⟨x.rate,x.rate_pos⟩

set_option maxHeartbeats 320000 in
/-- Use the least integer k for which the desired price inequality is
attainable. If there is no such row below the cap, take the cap itself.
In that case the same tree will rule out this last alternative. -/
theorem alternatives (Z : Kit K) (ops : Finset (Instruction Z x.S))
    (live : ∀ i ∈ F, i ≠ 0) (target : x.current ∈ F)
    (v : x.s) (hp : 0 < h)
    (small : ∀ᶠ p in paper Z, ∀ i ∈ F, height i (x.inUnits p) ≤ L i)
    (many : allowance F h L ≤ (x.power:ℝ)*h) (budget : 1/(Plan.budget x:ℝ) ≤ h) :
    ∃ C : Finset (Plan.Candidate x), ∀ᶠ P in paper Z,
      ∃ U : ↥(C.filter (Plan.accurate x)), Plan.treeAllowance x v P U.val ∧
        (U.val.2.val < x.limit → openRow x F Z ops v U.val.2.val h (x.inUnits P)) := by
  let G := Filter.map x.inUnits (paper Z)
  have base : G ≤ inCurrency Z := units_le x Z
  have boundG : ∀ᶠ p in G, ∀ i ∈ F, height i p ≤ L i := eventually_map.mpr small
  let miss (p : Money K) (l : ℕ) := ∀ j < l, ¬ openRow x F Z ops v j h p
  let k (p : Money K) := Nat.findGreatest (miss p) x.limit
  have cap (p) : k p ≤ x.limit := Nat.findGreatest_le _
  have lower (p) : miss p (k p) :=
    Nat.findGreatest_spec (P:=miss p) (Nat.zero_le _) (by intro j h; omega)
  let T (p) := if k p = 0 then -signed v.val x.current - 2*h else due x (k p-1) h
  have ceiling (p : Money K) :
      signed v.val x.current + T p ≤ max 0 (signed v.val x.current + due x x.limit h) := by
    unfold T
    split
    · exact le_max_of_le_left (by linarith)
    apply le_max_of_le_right
    apply add_le_add_right
    unfold due
    have e : k p-1 ≤ x.limit := (Nat.sub_le _ _).trans (cap p)
    have pos := HeightCount.log_pos
    gcongr
  have all : ∀ᶠ p in G, ∀ j, Valid Z v.val F ops p (quoteAt v.val h j) h →
      quoteAt v.val h j x.current ≤ height x.current p - T p := by
    refine Eventually.of_forall fun p j ok => ?_
    unfold T
    split
    · linarith only [(ok.1 x.current target)]
    · next hk =>
      exact (lt_of_not_ge (fun e => lower p (k p-1) (by omega) ⟨j,ok,e⟩)).le
  have pay := upper_price ops base hp live boundG target T _ ceiling all x.power
  obtain ⟨C,ok⟩ := pay _ _ _ (Plan.powered x x.power)
  let leaf := LeafCut.Tree.leaf (tpow x.T x.power)
  refine ⟨(insert leaf C) ×ˢ Finset.univ,?_⟩
  have nz := (Obj.map_eq_zero (Subtype.val : x.S → Plane) _).not.mpr (live _ target)
  filter_upwards [eventually_map.mp ok,Width.powered Z nz x.power] with P uses pow
  let p := x.inUnits P
  let i : Fin (x.limit+1) := ⟨k p,Nat.lt_succ_of_le (cap p)⟩
  have ready (small : k p < x.limit) : openRow x F Z ops v (k p) h p := by
    by_contra fail
    have later : miss p (k p+1) := by
      intro j le
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with lt|rfl
      · exact lower p j lt
      exact fail
    exact Nat.findGreatest_is_greatest (P:=miss p) (Nat.lt_succ_self (k p)) small later
  by_cases hk : k p = 0
  · refine ⟨⟨(leaf,i),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_insert_self ..,Finset.mem_univ _⟩,rfl⟩⟩,?_,ready⟩
    intro hn
    let H := (x.L.map (returnTo x.y)).pow x.power
    have sg := signed_le v.val H (U:=tpow x.T x.power) hn (j:=0) (fun a => by
      apply (v.val.abv_le_step_zpow_iff _ _).mp
      rw [zpow_zero]
      exact (IntegerEntry.power x.z x.integer a).bounded v.val.isNonarchimedean)
    change height (Raw.of H (tpow x.T x.power)).obj p +
      signed v.val (Raw.of H (tpow x.T x.power)).obj ≤
      (x.power:ℝ)*height x.current p - (k p:ℝ)*log 2
    have e : height (Raw.of H (tpow x.T x.power)).obj p =
        (x.power:ℝ)*height x.current p := by
      rw [←Plan.powered]
      simp only [height,p,Desk.inUnits,map_pow,pow,mul_div_assoc,mul_assoc]
    rw [e,hk,Nat.cast_zero,zero_mul,sub_zero]
    exact add_le_of_nonpos_right (by simpa using sg)
  obtain ⟨w,hw,eq,fee⟩ := uses
  refine ⟨⟨(w,i),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_insert_of_mem hw,Finset.mem_univ _⟩,eq⟩⟩,?_,ready⟩
  apply fee.mono
  have pos : 0 < (x.power:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have gap : log 2 ≤ (x.power:ℝ)*h := by
    apply HeightCount.log_upper.trans
    rw [mul_comm,←div_le_iff₀ pos]
    exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr x.positive)
      (Nat.cast_le.mpr x.budget_pos)).trans budget
  have cost : (x.power:ℝ)*T p = ((k p:ℝ)-1)*log 2 + (x.power:ℝ)*(3*h) := by
    rw [show T p = due x (k p-1) h from ite_eq_right hk,due,
      Nat.cast_sub (show 1 ≤ k p by omega),Nat.cast_one,mul_add,
      mul_div_cancel₀ _ pos.ne']
  change allowance F h L + (x.power:ℝ)*(height x.current p - T p + h) ≤
    (x.power:ℝ)*height x.current p - (k p:ℝ)*log 2
  linarith only [gap,cost,many]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
