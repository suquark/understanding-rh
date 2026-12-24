module
public import Supplement.Matrix.MatrixDiagonal
public import Supplement.Matrix.MatrixBatch
public import Supplement.Matrix.MatrixSlope

/-! Pass the computed diagonal and both integer maps directly
to the simultaneous price comparison, including coincident sites. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Reduction
open ExactPrice Algebraic
variable {n : ℕ}

theorem forward (A : Sq n) :
    (compute A).left * A * (compute A).right = form (entries A) :=
  (compute A).forward.trans (diagonal_eq A)

theorem backward (A : Sq n) :
    (compute A).undoL * form (entries A) * (compute A).undoR = A := by
  rw [show form (entries A) = (compute A).now from (diagonal_eq A).symm]
  exact (compute A).backward

theorem positive_entries (A : Sq n) (ha : A.det ≠ 0) (i : Fin n) : entries A i ≠ 0 := by
  have det := det_abs A (entries A) _ _ _ _ (forward A) (backward A)
  intro hz
  have zero := Finset.prod_eq_zero (s:=Finset.univ) (Finset.mem_univ i) hz
  exact ha (Int.natAbs_eq_zero.mp (det.trans zero))

variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]

theorem from_entries {J : Type*} [Finite J] (base : Batch (ShortFit.allowedKit K))
    (d : J → Unified.Task K) (p : ∀ j, ↥(d j).primes) (x y : J → Grid)
    (n : J → ℕ) [∀ j, NeZero (n j)]
    (A : ∀ j, Sq (n j)) (ha : ∀ j, (A j).det ≠ 0)
    (ε : J → ℝ) (he : ∀ j, 0 < ε j) :
    ∃ r : Batch (ShortFit.allowedKit K), base ≤ r ∧ ∀ q, r ≤ q →
      (∃ u, Algebraic.Exact q u) ∧ ∀ u, Algebraic.Exact q u → ∀ j,
        let prime := (p j).val.resPrime.val
        let D := dist (Survey.site (x j)) (Survey.site (y j))
        let t := ((d j).rate:ℝ)
        let P := price (d j) (p j) (x j) (y j) (A j) u
        let v i := padicValNat prime (entries (A j) i)
        if D = 0 then P = -(t * log prime * Finset.univ.inf' Finset.univ_nonempty v)
        else |P - D * log (∑ i, (prime:ℝ) ^ (-(t * v i)/D))| < ε j := by
  exact batch base d p x y (fun j => Fin (n j)) A
    (fun j => (compute (A j)).left) (fun j => (compute (A j)).right)
    (fun j => (compute (A j)).undoL) (fun j => (compute (A j)).undoR)
    (fun j => entries (A j)) (fun j => positive_entries (A j) (ha j))
    (fun j => forward (A j)) (fun j => backward (A j)) ε he

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Reduction
end
