module
public import RH.Prices.Layer.TreeGrid
public import RH.Prices.Fractions.CatRows
public import RH.Prices.Layer.StockExtend
public import RH.Prices.Layer.StockHyp

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock
variable {K I J T : Type} [Field K] {A : Rows K I} {B : Rows K J} {C : Rows K T}

open Cube
open Finset
open scoped BigOperators
variable {ι : Type} [Fintype ι] {r b : Cube.Batch}
local notation "Trial" => Cube.Checked.HeldCase

variable {X V : Type}

/-- Assign each leg either to one original site or to the same entry of
the three mesh rows. This is the only use of midpoint convexity for tensors. -/
def MidCost (p : Price K X) (e : I → X) (W : Obj K V) (u v w : Mesh ι X) : Prop :=
  ∀ j : V → I ⊕ (ι → ℕ),
    p (Obj.map (Sum.elim e w ∘ j) W) ≤
      (1-1/2) * p (Obj.map (Sum.elim e u ∘ j) W) +
        1/2 * p (Obj.map (Sum.elim e v ∘ j) W)

variable [Fintype X] [Fintype J] {Q : Rows K X}

/-- Only the two alignments of this layer, and comparison to a fixed
site, are needed during the halving schedule. -/
lemma mid_dist (cl : Settled Q.rows id) (u v w : J → X)
    (h : ∀ j, Q.sees fun d => Between d (u j) (v j) (w j) (1/2)) :
    Q.sees fun d =>
      (∀ i j, d (w i) (w j) ≤ d (u i) (u j)/2 + d (v i) (v j)/2) ∧
      (∀ i j, d (w i) (w j) ≤ d (v i) (u j)/2 + d (u i) (v j)/2) ∧
      (∀ i z, d (w i) z ≤ d (u i) z/2 + d (v i) z/2) := by
  have s := sharp_of_settled cl
  have ht : (1/2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have flip (i : J) : Q.sees fun d => Between d (v i) (u i) (w i) (1/2) := by
    filter_upwards [h i,Q.meaning] with p u₀ m
    let := m.space
    change Between (dist : Distance X) _ _ _ _ at u₀ ⊢
    rcases u₀ with ⟨a,b⟩
    constructor
    · rw [dist_comm,dist_comm (v i)]
      linarith only [b]
    · rw [dist_comm,dist_comm (v i)]
      linarith only [a]
  have fixed (z : X) : Q.sees fun d => Between d z z z (1/2) := by
    filter_upwards [Q.meaning] with p m
    let := m.space
    change Between (dist : Distance X) z z z (1/2)
    simp [Between]
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (s.joint ht (h i) (h j)).mono fun _ l => by linarith only [l]
  · exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (s.joint ht (flip i) (h j)).mono fun _ l => by linarith only [l]
  · exact eventually_all.mpr fun i => eventually_all.mpr fun z =>
      (s.joint ht (h i) (fixed z)).mono fun _ l => by linarith only [l]

variable [Fintype V] {Y : Type} {R : Rows K Y}

/-- Map a previously inserted layer forward only once. Affine retention
moves all prices on this finite layer to the final row. -/
lemma mid_price {a b : Y → Y}
    (up : ∀ W, ∀ᶠ p in R.rows, p W ≤ (1-1/2)*p (Obj.map a W)+1/2*p (Obj.map b W))
    {k : Y → X} (saved : Preserves R.rows k Q.rows) (W : Obj K V)
    (f : J → Y) :
    ∀ᶠ p in Q.rows, ∀ j : V → J,
      p (Obj.map (k ∘ f ∘ j) W) ≤ (1-1/2)*p (Obj.map (k ∘ a ∘ f ∘ j) W)
        + 1/2*p (Obj.map (k ∘ b ∘ f ∘ j) W) := by
  refine eventually_all.mpr fun j => ?_
  let U := Obj.map (f ∘ j) W
  let l : Line (Obj K Y) := .var U
  let r : Line (Obj K Y) := plus (.mul (1-1/2) (.var (Obj.map a U))) (.mul (1/2) (.var (Obj.map b U)))
  have h := saved.le l r (by simpa [l,r,plus] using up U)
  simpa [U,l,r,plus,Function.comp_def,Obj.map_map] using h
end FiniteStock
