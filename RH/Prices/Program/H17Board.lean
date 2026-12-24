-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Program.H17Threshold

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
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
    (small : ∀ᶠ p in paper (ShortFit.allowedKit K), ∀ i ∈ F, height i (x.inUnits p) ≤ L i)
    (many : allowance F h L ≤ (x.power:ℝ)*h) (budget : 1/(Plan.budget x:ℝ) ≤ h) :
    ∀ᶠ p in paper (ShortFit.allowedKit K), ∃ k : x.s → ℕ,
      (∑ v, k v) < x.limit ∧
      ∀ v, openRow x F (ShortFit.allowedKit K) ops v (k v) h (x.inUnits p) := by
  choose C ok using fun (v : x.s) =>
    alternatives x F (ShortFit.allowedKit K) ops live target v hp small many budget
  filter_upwards [Plan.paper_wall x C, eventually_all.mpr ok] with p check menus
  choose u cheap rows using menus
  let k := fun v => (u v).val.2.val
  have bound : (∑ v, k v) < x.limit := check u cheap
  refine ⟨k,bound,fun v => ?_⟩
  have small : k v < x.limit := lt_of_le_of_lt
    (Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) bound
  exact rows v small

theorem payment [PrimeBase K] (ops : Finset (Instruction (ShortFit.allowedKit K) x.S))
    (live : ∀ i ∈ F, i ≠ 0) (target : x.current ∈ F)
    (hp : 0 < h)
    (small : ∀ᶠ p in paper (ShortFit.allowedKit K), ∀ i ∈ F, height i (x.inUnits p) ≤ L i)
    (many : allowance F h L ≤ (x.power:ℝ)*h)
    (budget : 1/(Plan.budget x:ℝ) ≤ h) :
    ∀ᶠ p in paper (ShortFit.allowedKit K), ∃ j : x.s → Obj K x.S → ℕ,
       (∀ v, Valid (ShortFit.allowedKit K) v.val F ops (x.inUnits p) (quoteAt v.val h (j v)) h) ∧
       -(h + (Fintype.card ↥x.s:ℝ)*(3*h)) ≤
        (∑ v, (quoteAt v.val h (j v) (x.current) - x.inUnits p (Raw.of x.L x.T).obj * log 2)) + log (Charges.mass x.z) := by
  filter_upwards [same x F ops live target hp small many budget] with p ⟨k,bound,rows⟩
  choose j valid pay using rows
  refine ⟨j,valid,?_⟩
  have mass := Charges.mass_pos x.z x.integer x.live
  have good := Plan.log_bound x mass bound
  have pos : 0 < (x.power:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have rates : (∑ v : x.s, (k v:ℝ)*log 2 / (x.power:ℝ)) ≤
      log (Charges.mass x.z) + h := by
    rw [← Finset.sum_div,← Finset.sum_mul,div_le_iff₀ pos,mul_comm _ (x.power:ℝ)]
    exact good.trans (mul_le_mul_of_nonneg_left (add_le_add_right budget _) pos.le)
  have fee : (∑ v : x.s, due x (k v) h) ≤
      log (Charges.mass x.z) + h + (Fintype.card ↥x.s:ℝ)*(3*h) := by
    simpa only [due,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      using add_le_add_left rates ((Fintype.card ↥x.s:ℝ)*(3*h))
  have all : (∑ v : x.s, -due x (k v) h) ≤
      ∑ v, (quoteAt v.val h (j v) (x.current) - x.inUnits p (Raw.of x.L x.T).obj * log 2) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← root_height x (x.inUnits p)]
    linarith only [pay v]
  rw [Finset.sum_neg_distrib] at all
  linarith only [all,fee]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
