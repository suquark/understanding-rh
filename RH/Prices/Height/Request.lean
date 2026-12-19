module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.UniformBounds

/-!
# Certifying one requested tensor height and tolerance

The selected alphabet, its source inclusions and the delay are the
ones in `AtPrecision`. List the masks only when a schedule reads them.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Request
open Tensor TensorPrice
open scoped Pointwise Classical

variable {K S : Type} [Field K]

/-- The first grid only needs the number of entries, the desired
test height and the reciprocal tolerance. -/
def level (c e cells : ℕ) : ℕ := max (max c (3*e)) (1 + 2*Nat.clog 2 cells)

variable {c e : ℕ}

def needed (r : Raw K S) (c e : ℕ) := level c e (Nat.card r.X)

theorem needed_dim (r : Raw K S) {c e : ℕ} :
    1 + 2*bits r.X ≤ (needed r c e:ℝ) := by
  have bound : 1 + 2*(Nat.clog 2 (Nat.card r.X):ℝ) ≤ needed r c e := by
    exact_mod_cast (show 1 + 2*Nat.clog 2 (Nat.card r.X) ≤ needed r c e from le_max_right _ _)
  linarith only [bits_le_clog r.X,bound]

/-- Once the first table has been printed, one fixed purchase per positive
letter suffices. The heights can be chosen later as the list is consumed. -/
theorem finish [Finite S] [Nonempty S]
    (r : Raw K S) (V : Menu K S)
    (hc : 0 < c) (he : 0 < e)
    {J : ℕ} (hj : 0 < J) {B : Alpha K S}
    {τ : ℕ} (hit : Runs B J (r.obj^J) (needed r c e) (1/(needed r c e:ℝ)) τ)
    (sold : ∀ m y, (m,y) ∈ B → 0 < m → 3*e ≤ m ∧ Bought V m y) :
    AtPrecision V 1 r.obj c e := by
  have height : c ≤ needed r c e := by unfold needed level; omega
  have fee : 3*e ≤ needed r c e := by unfold needed level; omega
  have budget : 0 < 3*e := by positivity
  have first := hit.weaken (Nat.cast_le (α:=ℝ) |>.mpr height)
    (one_div_le_one_div_of_le (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr fee))
  refine Runs.change V.live hc he hj ?_ first
  intro m y hy hm u hu
  obtain ⟨wide,offer⟩ := sold m y hy hm
  obtain ⟨A,sa,d,hd,σ,t⟩ := offer.block hm hu
  exact ⟨A,sa,d,hd,σ,t.weaken le_rfl
    (one_div_le_one_div_of_le (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr wide))⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Request
