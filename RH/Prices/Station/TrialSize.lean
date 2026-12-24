-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Station.TrialBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace Certified.Watch
open ExactPrice
variable {K : Type} [Field K] (Z : Kit K)
open Certified.RationalRead.LocalBound.FiniteDemand

/-- Choose a mesh level for a fixed nonnegative cost bound. -/
def accuracy (C ε : ℝ) : ℕ := ⌈C/ε⌉₊

lemma accuracy_ok {C ε : ℝ} (he : 0 < ε) :
    1/((accuracy C ε:ℝ)+1) * C ≤ ε := by
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact (div_le_iff₀ he).mp ((Nat.le_ceil (C/ε)).trans (le_add_of_nonneg_right one_pos.le))

/-- Moving a finite layout through a family of displacements converging
pointwise to zero costs at most δ, simultaneously on the support. -/
lemma motion {A X : Type} [Finite X] (L : Layout A X) (f g : ℕ → A → Plane)
    (lim : ∀ i, Tendsto (fun n => dist (f n i) (g n i)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ q : ℚ, (q:ℝ) * log (Nat.card X) ≤ δ ∧
      ∀ᶠ n in atTop, ∀ i ∈ L.supp, dist (f n i) (g n i) ≤ q := by
  let d := accuracy (log (Nat.card X)) δ
  refine ⟨1 / ((d:ℚ)+1),?_⟩
  push_cast
  refine ⟨accuracy_ok hd, (eventually_all_finite L.finite_supp).mpr ?_⟩
  exact fun i _ => (lim i).eventually (ge_mem_nhds (by positivity))

end Certified.Watch
end
