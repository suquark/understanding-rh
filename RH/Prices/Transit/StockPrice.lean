module
public import RH.Prices.Transit.PayRows
public import RH.Prices.Stock.StockClause

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open TensorHeight TensorHeight.Panel
variable {K S T : Type} [Field K]

open TensorHeight.Checked (comparisons capRow)

def Frontier (w : Cube.Checked.Outline K) (γ : ℝ) (D C Y : Menu K w.B) (p : Price K w.B) :=
  let u := p (Raw.edge K w.start w.stop (Fin 2)).obj
  (0 < u ∧ Pass w (fun x => p x / u) ∧
    pay p D ≤ pay p C + (γ-1)*u ∧ pay p C + (γ-10)*u ≤ pay p Y) ∨
    (pay p D ≤ pay p C ∧ pay p C + w.C * label p id ≤ pay p Y)

def charge {V : Type} (p : Price K S) (u : Row K S V) := pay p u.1 - pay p u.2.1

lemma pay_nonneg (R : Rows K S) (A : Menu K S) : ∀ᶠ p in R.rows, 0 ≤ pay p A := by
  obtain ⟨x,m⟩ := A.nonempty
  exact (R.laws.nonneg x).mono fun p h => h.trans (le_pay p m)

lemma pay_note {p : Price K S} (zero : p 0 = 0) (unit : pay p 1 = 0) (x : Obj K S) :
    pay p (note x) = p x := by
  unfold note
  split
  · next e => rw [e,zero,unit]
  · exact pay_single _ _

lemma limits (R : Rows K S) (A : Menu K S) (m N : ℕ)
    (L : List (Row K S ℤ)) (hn : ∀ u ∈ L, u.2.2 ≤ (N:ℤ)) :
    let P := build A m N L
    ∀ᶠ p in R.rows, let gap := pay p P.2 - (pay p P.1 + N * pay p A)
      0 ≤ gap ∧ ∀ u ∈ L, m * charge p u - (u.2.2 : ℝ) * pay p A ≤ gap := by
  induction L with
  | nil =>
    filter_upwards [pay_one R,pay_pow R A N] with p e h
    simp [build,e,h]
  | cons u l ih =>
    rw [List.forall_mem_cons] at hn
    let P := build A m N l
    let k := ((N:ℤ)-u.2.2).toNat
    have z : (k:ℝ) = N - (u.2.2:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hn.1)
    filter_upwards [ih hn.2,pay_pow R u.1 m,pay_pow R u.2.1 m,pay_pow R A k,
      pay_mul R P.1 (u.2.1^m),pay_mul R P.2 (u.2.1^m),pay_mul R P.1 (u.1^m),
      pay_mul R (P.1*u.1^m) (A^k)] with p small i j t x y w g
    let D := pay p P.2 - (pay p P.1 + N * pay p A)
    let D' := pay p (P.2*u.2.1^m ⊔ P.1*u.1^m*A^k) - (pay p (P.1*u.2.1^m) + N*pay p A)
    have keep : D ≤ D' := by
      unfold D D'
      rw [pay_sup,x,y,le_sub_iff_add_le]
      apply le_max_of_le_left
      linarith only
    refine ⟨small.1.trans keep,?_⟩
    rw [List.forall_mem_cons]
    refine ⟨?_,fun x hx => (small.2 _ hx).trans keep⟩
    change m * charge p u - (u.2.2:ℝ) * pay p A ≤ D'
    unfold D' charge
    rw [pay_sup,x,j,g,w,i,t,z,le_sub_iff_add_le]
    apply le_max_of_le_right
    linarith only

end FiniteStock
