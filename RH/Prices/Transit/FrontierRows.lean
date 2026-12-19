module
public import RH.Prices.Transit.StockCost

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open TensorHeight TensorHeight.Panel
variable {K S T : Type} [Field K]

open TensorHeight.Checked (comparisons capRow)
variable {w : Cube.Checked.Outline K}

theorem boundary (w : Cube.Checked.Outline K) (star : Stock.Star w) (n : ℕ) (A : Rows K w.B) :
    let U := Menu.single (Raw.edge K w.start w.stop (Fin 2)).obj (Raw.edge_ne _ _ _ _)
    let P := outputs U n w.C w.window.scale w.window.pairs.length
      ((comparisons w).map (capRow w.window.scale))
    ∀ᶠ p in A.rows, Frontier w n P.1 P.2.1 P.2.2 p := by
  intro U
  let m := w.window.scale
  let I := (comparisons w).map (capRow m)
  let P := build U m (pad I) I
  let X := P.1*U^(pad I)
  let Z := P.2
  let k := copies (n+4) w.C m (Fintype.card w.B) w.window.pairs.length I
  filter_upwards [classification A U star (n+4) w.C,pay_nonneg A U,
    A.laws.nonneg (Raw.label K (id:w.B→w.B) (Fin 2)).obj,
    pay_pow A U (n+1),pay_pow A U 4,pay_pow A U n,pay_pow A X (2*k),pay_pow A X k,
    pay_reps A Z k,pay_reps A Z (2*k),pay_mul A (U^(n+1)) (X^(2*k)),pay_mul A (U^4) (X^k),
    pay_mul A (U^4*X^k) (repeatRows Z k),pay_mul A (U^n) (repeatRows Z (2*k))]
    with p cs na nn h1 h2 h3 h4 h5 h6 h7 w₁ w₂ w₃ w₄
  change Frontier w n (U^(n+1)*X^(2*k)) (U^4*X^k*repeatRows Z k) (U^n*repeatRows Z (2*k)) p
  unfold Frontier
  dsimp only
  have eq : pay p U = p (Raw.edge K w.start w.stop (Fin 2)).obj := pay_single p _
  rw [← eq,w₁,w₃,w₄,w₂,h1,h2,h3,h4,h5,h6,h7]
  change pay p X ≤ pay p Z ∧ ((0 < pay p U ∧ Pass w (fun x => p x / pay p U)) ∨
        (↑(n+4:ℕ):ℝ)*pay p U + (w.C:ℝ)*label p id ≤ k * (pay p Z - pay p X)) at cs
  obtain ⟨mono,split⟩ := cs
  rcases split with ⟨a,b⟩|off
  · left
    refine ⟨a,b,?_⟩
    have lt := mul_le_mul_of_nonneg_left mono (Nat.cast_nonneg (α:=ℝ) k)
    push_cast
    constructor <;> linarith only [lt,na]
  · right
    have lo := mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.C) (show 0 ≤ label p id from nn)
    have wt := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) na
    push_cast at off ⊢
    constructor <;> linarith only [off,lo,na,wt]
end FiniteStock
