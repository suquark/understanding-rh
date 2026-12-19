module
public import RH.Prices.Program.H17Threshold

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

open Ledger.Docket.HeightRows
variable {Z : Kit K} {h : ℝ} (x : Leaf K) {L : Obj K x.S → ℕ} (F : Finset (Obj K x.S))

theorem same [PrimeBase K] (ops : Finset (Instruction (ShortFit.allowedKit K) x.S))
    (live : ∀ i ∈ F, i ≠ 0) (target : x.current ∈ F)
    (hp : 0 < h)
    (small : ∀ᶠ p in paper (ShortFit.allowedKit K), ∀ i ∈ F, height i p ≤ L i)
    (many : allowance F h L ≤ (x.power:ℝ)*h) (scale : 1/(Plan.budget x:ℝ) ≤ h) :
    ∀ᶠ p in paper (ShortFit.allowedKit K), ∃ k : x.s → ℕ,
      (∑ v, k v) < x.limit ∧
      ∀ v, openRow x F (ShortFit.allowedKit K) ops v (k v) h p := by
  choose C ok using fun (v : x.s) =>
    alternatives x F (ShortFit.allowedKit K) ops live target v hp small many scale
  filter_upwards [Plan.paper_wall x C, eventually_all.mpr ok] with p check menus
  choose u cheap rows using menus
  let k := fun v => Plan.depthOf x v (u v).val
  have bound : (∑ v, k v) < x.limit := check u cheap
  refine ⟨k,bound,fun v => ?_⟩
  have small : k v < x.limit := lt_of_le_of_lt
    (Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) bound
  by_contra miss
  exact Nat.findGreatest_is_greatest (P:=fun j => Plan.near x v j (u v).val)
    (Nat.lt_succ_self _) small (rows v _ small miss)

theorem payment [PrimeBase K] (ops : Finset (Instruction (ShortFit.allowedKit K) x.S))
    (live : ∀ i ∈ F, i ≠ 0) (target : x.current ∈ F)
    (hp : 0 < h)
    (small : ∀ᶠ p in paper (ShortFit.allowedKit K), ∀ i ∈ F, height i p ≤ L i)
    (many : allowance F h L ≤ (x.power:ℝ)*h) (scale : 1/(Plan.budget x:ℝ) ≤ h) :
    ∀ᶠ p in paper (ShortFit.allowedKit K), ∃ j : x.s → Obj K x.S → ℕ,
       (∀ v, Valid (ShortFit.allowedKit K) v.val F ops p (quoteAt v.val h (j v)) h) ∧
       -(h + (Fintype.card ↥x.s:ℝ)*(3*h)) ≤
        (∑ v, (quoteAt v.val h (j v) (x.current) - p (Raw.of x.L x.T).obj * log 2)) + log (Charges.mass x.z) / 2 := by
  filter_upwards [same x F ops live target hp small many scale] with p ⟨k,bound,rows⟩
  choose j valid pay using rows
  refine ⟨j,valid,?_⟩
  have mass : 0 < Charges.mass x.z := by
    let w := PrimeBase.atInfinity K
    exact Nat.cast_pos.mp (Real.sqrt_pos.mp
      ((Charges.arch_mass x.z x.integer w) ▸ Price.archEu_pos w x.live))
  have good := Plan.log_bound x mass bound
  have pos : 0 < (x.power:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have rates : (∑ v : x.s, (k v:ℝ)*log 2 / (x.power:ℝ)) ≤
      log (Charges.mass x.z) / 2 + h := by
    rw [← Finset.sum_div,← Finset.sum_mul,div_le_iff₀ pos,mul_comm _ (x.power:ℝ)]
    exact good.trans (mul_le_mul_of_nonneg_left (add_le_add_right scale _) pos.le)
  have fee : (∑ v : x.s, due x (k v) h) ≤
      log (Charges.mass x.z)/2 + h + (Fintype.card ↥x.s:ℝ)*(3*h) := by
    simpa only [due,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      using add_le_add_left rates ((Fintype.card ↥x.s:ℝ)*(3*h))
  have all : (∑ v : x.s, -due x (k v) h) ≤
      ∑ v, (quoteAt v.val h (j v) (x.current) - p (Raw.of x.L x.T).obj * log 2) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← root_height x p]
    linarith only [pay v]
  rw [Finset.sum_neg_distrib] at all
  linarith only [all,fee]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
