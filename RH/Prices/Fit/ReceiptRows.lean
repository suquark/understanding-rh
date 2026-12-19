module
public import RH.Tensor.Comparison.ProofTree
public import RH.Prices.Sampling.FitBook
public import RH.Prices.Fit.FitFace
public import RH.Prices.Sampling.FitPull
public import RH.Tensor.Cost.Labels
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open Filter Receipts
open scoped Classical Pointwise
namespace ShortFit.Face
variable {K S T I : Type} [Field K]

variable (p : Face K S)

/-- A ticket records an upper bound for one factor. Any word in such
tickets pays for its product, on all sufficiently late readings. -/
lemma word_bound {V : Set (Ticket K S)}
    (costs : ∀ a ∈ V, ∀ᶠ u in p.rows, u a.1 ≤ (cost a:ℝ))
    {k : ℕ} {a : Ticket K S} (ha : a ∈ V^k) :
    ∀ᶠ u in p.rows, u a.1 ≤ (cost a:ℝ) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero,Set.mem_one] at ha
    subst a
    simpa only [Prod.fst_one,cost_one,Rat.cast_zero,id_eq] using
      p.ok.one.mono (fun _ h => h.le)
  | succ k ih =>
    rw [pow_succ] at ha
    obtain ⟨b,hb,c,hc,rfl⟩ := ha
    rw [Prod.fst_mul,cost_mul,Rat.cast_add]
    by_cases hz : b.1*c.1 = 0
    · filter_upwards [p.ok.zero,p.ok.nonneg b.1,p.ok.nonneg c.1,ih hb,costs _ hc]
        with u z l r x y
      rw [hz]
      exact z.le.trans (add_nonneg (l.trans x) (r.trans y))
    filter_upwards [p.ok.mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),
      ih hb,costs _ hc] with _ h x y
    exact h.trans_le (add_le_add x y)

end ShortFit.Face
end
