module
public import Supplement.Matrix.MatrixDemand
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
/-! Integral row and column transformations as two explicit local matrices.
Only the two identities with the supplied diagonal form are required. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords

variable {I : Type} [Fintype I] {K : Subfield ℂ} [NumberField K]
  (Z : Kit K) (d : Unified.Task K) (p : ↥d.primes)

def coeff (K : Subfield ℂ) (A : Matrix I I ℤ) (i : I × I) : K := A i.1 i.2

def price (x y : Grid) (A : Matrix I I ℤ) (u : Unified.Row K) :=
  (d.rate:ℝ) * u.P d p (ticket (Layout.wire (Survey.site x) (Survey.site y) I) (coeff K A))

theorem transformed (x y : Grid) (A U V : Matrix I I ℤ)
    (hn : coeff K A ≠ 0) (ho : coeff K (U*A*V) ≠ 0) :
    ∀ᶠ u in demand Z, price d p x y (U*A*V) u ≤ price d p x y A u := by
  let a := Survey.site x
  let b := Survey.site y
  let L := Layout.wire a b I
  let row (z : (I × I) × (I × I)) : K := U z.2.1 z.1.1
  let col (z : (I × I) × (I × I)) : K := V z.1.2 z.2.2
  have hu : (L.prod L).Pure row := by
    apply Layout.At.pure (s:=a)
    intro i j h
    unfold row
    rw [h.1.1 rfl,h.2.1 rfl]
  have hv : (L.prod L).Pure col := by
    apply Layout.At.pure (s:=b)
    intro i j h
    unfold col
    rw [h.1.2 rfl,h.2.2 rfl]
  have small (z) : p.val.reading (row z * col z) ≤ 1 := by
    rw [←Int.cast_mul]
    exact p.val.int_le_one _
  have val (z : I × I) : coeff K (U*A*V) z =
      ∑ i, coeff K A i * (row (i,z) * col (i,z)) := by
    simp only [coeff,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,row,col,Fintype.sum_prod_type,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have fixedPage (T : I × I → K) : Obj.map snap (ticket L T) = ticket L T := by
    have e : L.map snap = L := by
      simp only [L,Layout.wire,Layout.map_prod,Layout.map_atom,
        (show snap a = a from site_fixed x),(show snap b = b from site_fixed y)]
    change Obj.map snap (Raw.of L T).obj = (Raw.of L T).obj
    rw [←Raw.map_obj]
    change (Raw.of (L.map snap) T).obj = _
    rw [e]
  have h := hot Z d p ⟨∅,by simp [RationalSites],
    .kernel L L (coeff K A) (coeff K (U*A*V)) hn ho _ (hu.mul hv) small val⟩
    (by simp only [hits,LocalTest.map,fixedPage])
  filter_upwards [h] with u h
  exact mul_le_mul_of_nonneg_left (sub_nonpos.mp h) d.rate_real.le

variable [DecidableEq I]

def form (s : I → ℕ) : Matrix I I ℤ := Matrix.diagonal (fun i => (s i : ℤ))

omit [Fintype I] [NumberField K] in
theorem form_values (s : I → ℕ) :
    coeff K (form s) = diag (fun i => (s i:K)) := by
  ext i
  simp [coeff,form,Matrix.diagonal_apply,diag]

variable [Nonempty I]

theorem same_price (x y : Grid) (A : Matrix I I ℤ) (s : I → ℕ) (hs : ∀ i, s i ≠ 0)
    (U V U' V' : Matrix I I ℤ) (f : U*A*V = form s) (g : U'*form s*V' = A) :
    ∀ᶠ u in demand Z, price d p x y A u = localPrice d p x y (fun i => (s i:K)) u := by
  have h : coeff K (form s) ≠ 0 := by
    rw [form_values]
    exact live (fun i => Nat.cast_ne_zero.mpr (hs i))
  have hn : coeff K A ≠ 0 := by
    intro he
    have e : A = 0 := by
      ext i j
      have eq : (A i j : K) = 0 := congrFun he (i,j)
      exact_mod_cast eq
    rw [← f,e,mul_zero,zero_mul] at h
    exact h (by ext; simp [coeff])
  have forward := transformed Z d p x y A U V hn (f.symm ▸ h)
  have reverse := transformed Z d p x y (form s) U' V' h (g.symm ▸ hn)
  rw [f] at forward
  rw [g] at reverse
  filter_upwards [forward,reverse] with u lo hi
  refine (hi.antisymm lo).trans ?_
  rw [price,form_values]
  rfl

variable [PrimeBase K]

theorem matrix_price (x y : Grid) (A : Matrix I I ℤ) (s : I → ℕ) (hs : ∀ i, s i ≠ 0)
    (U V U' V' : Matrix I I ℤ) (f : U*A*V = form s) (g : U'*form s*V' = A)
    (hd : 0 < dist (Survey.site x) (Survey.site y)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in demand Z, |price d p x y A u -
      phi p.val.resPrime.val s d.rate (dist (Survey.site x) (Survey.site y))| < ε := by
  filter_upwards [same_price Z d p x y A s hs U V U' V' f g,diagonal Z d p x y s hs hd he]
    with u eq law
  rwa [eq]

theorem matrix_point (x : Grid) (A : Matrix I I ℤ) (s : I → ℕ) (hs : ∀ i, s i ≠ 0)
    (U V U' V' : Matrix I I ℤ) (f : U*A*V = form s) (g : U'*form s*V' = A) :
    ∀ᶠ u in demand Z,
      price d p x x A u = -((d.rate:ℝ) * log (p.val.resPrime.val:ℝ) *
          Finset.univ.inf' Finset.univ_nonempty (fun i => padicValNat p.val.resPrime.val (s i))) := by
  filter_upwards [same_price Z d p x x A s hs U V U' V' f g,point Z d p x s hs]
    with u eq law
  rwa [eq]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
end
