module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Joint.Prepare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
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

variable {J : Type}
lemma upper {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (p q z : J → I) (hz : ∀ i, ∀ᶠ w in G, Pose.Between (rate w) (p i) (q i) (z i) t)
    (s : Finset J) (static : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (L : Layout J Y) (T : Y → K) (ne : T ≠ 0) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in G, r.money (L.map z) T w ≤
      (1-t)*r.money (L.map p) T w + t*r.money (L.map q) T w + ε := by
  let f := fun (a : J → I) => r.money (L.map a) T
  have h : r.Billable f := by
    refine ⟨Y,inferInstance,L.map Sum.inr,T,1,fun _ => 0,by norm_num,ne,fun a => ?_⟩
    exact Eventually.of_forall fun w => by
      simp [f,placed,← Layout.map_comp,Function.comp_def]
  exact r.prepare.joint r.self r.comm r.bound s ht hz static h pos

end Quotation
end Certified.Kit.LocalSheet.Dynamic
end
