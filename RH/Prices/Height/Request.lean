module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.UniformBounds

/-!
# Certifying one requested tensor height and tolerance

Reserve half the tolerance for the initial comparison and half for
replacing the issued letters.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Request
open Tensor TensorPrice

variable {K S : Type} [Field K]

/-- The first grid only needs the number of entries, the desired
test height and the reciprocal tolerance. -/
def level (c e cells : ℕ) : ℕ := max (max c (2*e)) (1 + 2*Nat.clog 2 cells)

def needed (r : Raw K S) (c e : ℕ) := level c e (Nat.card r.X)

theorem needed_dim (r : Raw K S) {c e : ℕ} :
    1 + 2*bits r.X ≤ (needed r c e:ℝ) := by
  have bound : 1 + 2*(Nat.clog 2 (Nat.card r.X):ℝ) ≤ needed r c e := by
    exact_mod_cast (show 1 + 2*Nat.clog 2 (Nat.card r.X) ≤ needed r c e from le_max_right _ _)
  linarith only [bits_le_clog r.X,bound]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Request
