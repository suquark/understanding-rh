module
public import RH.Tensor.Layout.Restrictions
public import Mathlib.Data.Rat.Cast.Order
public import RH.Tensor.Cost.Sums
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor

variable {S X Y : Type} [Fintype X] [Fintype Y]

variable {I : Type} [Fintype I]

/-- Traverse the finite list, trying +1 first. Keep it if the squared
norm increases by at most the new column's squared norm. -/
def tintList [DecidableEq X] (f : I → X → ℚ) (ρ : I → ℚ) (l : List X) (hl : l.Nodup) :
    {σ : X → ℤ // (∀ x, σ x = 1 ∨ σ x = -1) ∧
      ∑ i, ρ i * (∑ x ∈ l.toFinset, σ x * f i x) ^ 2 ≤ ∑ i, ∑ x ∈ l.toFinset, ρ i * f i x ^ 2} := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | cons x l ih =>
    let s := l.toFinset
    have hx : x ∉ s := by simpa [s] using hl.notMem
    rw [List.toFinset_cons]
    obtain ⟨σ,hσ,h⟩ := ih hl.of_cons
    let z (i) := ∑ y ∈ s, σ y * f i y
    let P (e : ℤ) := ∑ i, ρ i * (z i + e * f i x) ^ 2 ≤ ∑ i, ρ i * z i ^ 2 + ∑ i, ρ i * f i x ^ 2
    let step : {e : ℤ // (e = 1 ∨ e = -1) ∧ P e} := by
      if p : P 1 then exact ⟨1,Or.inl rfl,p⟩
      else
        refine ⟨-1,Or.inr rfl,?_⟩
        unfold P at p ⊢
        simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at p ⊢
        have a : ∑ i, (ρ i * (z i + f i x)^2 + ρ i * (z i - f i x)^2) =
            ∑ i, (2*(ρ i*z i^2) + 2*(ρ i*f i x^2)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at a
        linarith only [p,a]
    obtain ⟨e,he,h'⟩ := step
    let τ (y) := if y = x then e else σ y
    refine ⟨τ, fun y => ?_, ?_⟩
    · unfold τ; split
      · exact he
      · exact hσ y
    have t (i) : ∑ y ∈ insert x s, τ y * f i y = z i + e * f i x := by
      rw [Finset.sum_insert hx, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        have : y ≠ x := by rintro rfl; exact hx hy
        simp [τ, this]
      · simp [τ]
    change ∑ i, ρ i * (∑ y ∈ insert x s, τ y * f i y) ^ 2 ≤
      ∑ i, ∑ y ∈ insert x s, ρ i * f i y ^ 2
    simp only [t, Finset.sum_insert hx, Finset.sum_add_distrib]
    rw [add_comm]
    exact h'.trans (add_le_add_left h _)


/-- A digit can be nonzero only at odd entries. Of the two global
signs at least one makes the residual sum of absolute values no larger. -/
lemma twoSigns (t d : ℤ) (h : d = 0 ∨ ((d = 1 ∨ d = -1) ∧ t % 2 ≠ 0)) :
    |t-d| + |t+d| = 2*|t| := by
  rcases h with rfl|⟨h,h'⟩
  · simp [two_mul]
  have z : t ≠ 0 := fun h => h' (by simp [h])
  rcases h with rfl|rfl <;> rcases lt_or_gt_of_ne z with neg|pos <;>
    simp only [abs_eq_max_neg] <;> omega

/-- One column of signed binary digits, shared across all coordinates
of the weighted quadratic form. -/
def nextDigit [DecidableEq X] (order : List X) (nd : order.Nodup)
    (all : order.toFinset = Finset.univ) (f : I → X → ℚ) (ρ : I → ℚ)
    (pos : ∀ i, 0 ≤ ρ i) (t : X → ℤ) :
    { b : X → ℤ // (∀ x, |b x| ≤ 1) ∧
        (∑ i, ρ i * (∑ x, b x * f i x) ^ 2 ≤ ∑ i, ∑ x, ρ i * f i x ^ 2) ∧
        (∀ x, b x + 2 * ((t x - b x) / 2) = t x) ∧
        2 * ∑ x, |(t x - b x) / 2| ≤ ∑ x, |t x| } := by
  let s := Finset.univ.filter fun x => t x % 2 ≠ 0
  let l := order.reverse.filter (fun x => decide (x ∈ s))
  have sub : l.toFinset = s := by
    ext x
    have mem : x ∈ order := by simpa using (show x ∈ order.toFinset by simp [all])
    simp [l,mem]
  obtain ⟨σ,hσ,h⟩ := tintList f ρ l ((List.nodup_reverse.mpr nd).filter _)
  rw [sub] at h
  let d (x) := if x ∈ s then σ x else 0
  have bound (x) : |d x| ≤ 1 := by
    by_cases hx : x ∈ s <;> rcases hσ x with e|e <;> simp [d,hx,e]
  have energy : ∑ i, ρ i * (∑ x, d x * f i x) ^ 2 ≤ ∑ i, ∑ x, ρ i * f i x ^ 2 := by
    have row (i) : ∑ x, d x * f i x = ∑ x ∈ s, σ x * f i x := by
      simp [d, apply_ite Int.cast, ite_mul]
    simp only [row]
    exact h.trans (Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => mul_nonneg (pos _) (sq_nonneg _))
  have parity (x) : d x + 2 * ((t x - d x)/2) = t x ∧
      -d x + 2 * ((t x - -d x)/2) = t x := by
    by_cases hx : x ∈ s <;> rcases hσ x with e|e <;> simp only [d,hx,↓reduceIte,e] <;>
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and] at hx <;> omega
  have halves (b : X → ℤ) (hb : ∀ x, b x + 2 * ((t x - b x)/2) = t x) :
      2 * ∑ x, |(t x - b x)/2| = ∑ x, |t x-b x| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have eq : 2 * ((t x-b x)/2) = t x - b x := by have := hb x; omega
    simpa only [abs_mul,abs_of_pos (show (0:ℤ) < 2 by decide)] using congrArg abs eq
  by_cases keep : ∑ x, |t x-d x| ≤ ∑ x, |t x|
  · exact ⟨d,bound,energy,fun x => (parity x).1,
      (halves d fun x => (parity x).1).trans_le keep⟩
  refine ⟨(fun x => -d x),fun x => by simpa using bound x,?_,fun x => (parity x).2,?_⟩
  · simpa only [Int.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_sq] using energy
  rw [halves _ fun x => (parity x).2]
  have balance : (∑ x, |t x-d x|)+(∑ x, |t x+d x|) = 2*∑ x, |t x| := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => twoSigns _ _ ?_
    by_cases hx : x ∈ s
    · exact Or.inr ⟨by simpa [d,hx] using hσ x, (Finset.mem_filter.mp hx).2⟩
    exact Or.inl (by simp [d,hx])
  simp only [sub_neg_eq_add]
  omega

/-- The returned rows are digits in order of increasing binary place.
The pointwise expansion is exact, and each digit has the same energy bound. -/
def rowDigits [DecidableEq X] (order : List X) (nd : order.Nodup)
    (all : order.toFinset = Finset.univ) (f : I → X → ℚ) (ρ : I → ℚ)
    (pos : ∀ i, 0 ≤ ρ i) (n : ℕ) (t : X → ℤ) (small : ∑ x, |t x| < (2:ℤ)^n) :
    { d : Fin n → X → ℤ // (∀ x, ∑ j, 2^j.val * d j x = t x) ∧
      ∀ j, (∀ x, |d j x| ≤ 1) ∧
      ∑ i, ρ i * (∑ x, d j x * f i x) ^ 2 ≤ ∑ i, ∑ x, ρ i * f i x ^ 2 } := by
  induction n generalizing t with
  | zero =>
    refine ⟨fun _ _ => 0,fun x => ?_,fun j => Fin.elim0 j⟩
    have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun y => |t y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    simp only [pow_zero] at small
    have : |t x| < 1 := le.trans_lt small
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    rw [abs_lt] at this
    omega
  | succ n ih =>
    obtain ⟨b,bound,energy,parity,drop⟩ := nextDigit order nd all f ρ pos t
    let r (x) := (t x - b x) / 2
    have hr : ∑ x, |r x| < (2:ℤ)^n := by
      rw [pow_succ] at small
      unfold r
      omega
    obtain ⟨d,s,pay⟩ := ih r hr
    refine ⟨Fin.cons b d,fun x => ?_,?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,one_mul,
        pow_succ',mul_assoc,← Finset.mul_sum,s]
      exact parity x
    · intro j
      exact Fin.cases (by simpa only [Fin.cons_zero] using And.intro bound energy)
        (fun j => by simpa only [Fin.cons_succ] using pay j) j

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
