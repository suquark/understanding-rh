module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Joint.LocalCuts
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace Certified.Kit.LocalSheet.Dynamic
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {rate : Ω → I → I → ℝ}

namespace Quotation
variable (r : Quotation G v rate)
variable {A Y R : Type} [Finite Y] [Finite R]

lemma adjacent (Q : ℕ) (hQ : 0 < Q) (P N : ℕ → Prop)
    (bottom : P 0) (top : N (Q-1))
    (inside : ∀ j, j+2 ≤ Q → P (j+1) ∨ N j)
    {U : Prop} (done : ∀ j, j < Q → P j → N j → U) : U := by
  by_contra none
  have run : ∀ i, i < Q → P i := by
    intro i hi
    induction i with
    | zero => exact bottom
    | succ i ih =>
      rcases inside i (by omega) with h|h
      · exact h
      exact False.elim (none (done i (by omega) (ih (by omega)) h))
  exact none (done (Q-1) (by omega) (run _ (by omega)) top)

variable {J : Type} {i : J} {a b : I} {k : ℕ} {ε : ℝ} {z₀ : J → I}
lemma paired [Fintype A] [Nonempty A]
    (hk : 0 < (k : ℝ))
    (hl : r.loss + 4*r.σ ≤ k * ε) :
    Pose.Paired G (rate) (r.Funded i A k) i a b z₀ ε := by
  intro f hb α β fwd bwd u done
  obtain ⟨Y,_,L,T,u₀,hi,hT,hf⟩ := id hb
  let Q := Fintype.card A
  let c (j : ℕ) := increment Q 1 j / k
  let P (j : ℕ) w := f z₀ w ≤ α (c j) w + ε
  let N (j : ℕ) w := f z₀ w ≤ β (c j) w + ε
  have cost (j : ℕ) : k * c j = increment Q 1 j := mul_div_cancel₀ _ hk.ne'
  have positive : 0 < Q := Fintype.card_pos
  have slack : r.σ ≤ k * ε := by linarith only [hl,r.loss_nn,r.slack_nn]
  have shift : r.Funded i A k (fun z w => f z w - ε) := by
    refine ⟨Y,inferInstance,L,T,fun w => u₀ w + k*ε,hi,hT,fun z => ?_⟩
    filter_upwards [hf z] with w h
    linarith only [h]
  have first : ∀ᶠ w in G, P 0 w := by
    refine (fwd (c 0) _ shift (r.pull_self hk hT hi hf ?_ slack)).mono
      fun _ h => sub_le_iff_le_add.mp h
    rw [cost,bottom_cost,one_mul,Nat.card_eq_fintype_card]
  have last : ∀ᶠ w in G, N (Q-1) w := by
    refine (bwd (c (Q-1)) _ shift (r.pull_self hk hT hi hf ?_ slack)).mono
      fun _ h => sub_le_iff_le_add.mp h
    have eq : -increment Q 1 (Q-1) = log Q := by
      simpa only [Nat.sub_add_cancel positive,one_mul] using top_cost (Q-1) 1
    rw [mul_neg,cost,eq,Nat.card_eq_fintype_card]
  have inside (j : ℕ) (bj : j + 2 ≤ Q) : ∀ᶠ w in G, P (j+1) w ∨ N j w := by
    obtain ⟨R,_,_,U,V,he,hU,hV⟩ := both_cuts v T
      (d := 1) j bj
    let L₀ := (atom (z₀ i) A).prod (placed L z₀)
    let L' := L₀.prod (Layout.wire a b R)
    have nz := tmul_wire_ne R hT
    let t := fun j : Bool => if j then U else flipWire V
    have sum : (∑ j, t j) = tmul T (wire R K) := by simp [t,he]
    have hit := r.sum_hit L' t (sum ▸ nz)
    rw [sum] at hit
    have forward := r.keep (U := U) (c := c (j+1)) (ε := ε)
      hk hT hi hf (by rw [cost]; exact hU) (fwd (c (j+1)))
    have backward := r.keep (U := V) (c := -c j) (ε := ε)
      hk hT hi hf (by rw [mul_neg,cost]; exact hV) (bwd (c j))
    filter_upwards [forward,backward,hit,r.product L₀ (Layout.wire a b R) hT (wire_ne K R),hf z₀,r.wired a b R, r.comm a b]
      with w fw bw take mul eval record symm
    have eq : k * f z₀ w + u₀ w + rate w a b * log (Nat.card R) - r.σ ≤
        r.money L' (tmul T (wire R K)) w := by
      rw [mul,show r.money L₀ T w = _ from eval]
      linarith only [(abs_le.mp record).1]
    obtain ⟨i',ne,le⟩ := take
    replace le := eq.trans le
    cases i' with
    | true =>
      left
      apply fw ne
      change _ ≤ r.money L' U w + _ at le
      unfold L' L₀ at le
      linarith only [le,hl]
    | false =>
      right
      change _ ≤ r.money L' (flipWire V) w + _ at le
      unfold L' at le
      rw [r.swap,symm] at le
      have nv : V ≠ 0 := fun h => ne (by simp [h,t,flipWire, funext_iff])
      apply bw nv
      unfold L₀ at le
      linarith only [le,hl]
  have internal : ∀ᶠ w in G, ∀ j ∈ Finset.range Q, j+2 ≤ Q → P (j+1) w ∨ N j w := by
    apply (eventually_all_finite (Finset.range Q).finite_toSet).mpr
    intro j _
    by_cases h : j+2 ≤ Q
    · exact (inside j h).mono fun _ r _ => r
    · exact Eventually.of_forall fun _ k => (h k).elim
  filter_upwards [first,last,internal,
    (eventually_all_finite (Finset.range Q).finite_toSet).mpr fun j _ => done (c j)]
    with w lo hi mid finish
  exact adjacent Q positive (fun j => P j w) (fun j => N j w) lo hi
    (fun j hj => mid j (Finset.mem_range.mpr (by omega)) hj)
    (fun j hj => finish j (Finset.mem_range.mpr hj))

end Quotation
end Certified.Kit.LocalSheet.Dynamic
end
