module
public import RH.Digits.Recovery.BinomialRead
public import RH.Coefficients.Bose.TapPL
public import RH.Bounds.PrimePowers.Sensors.Holds
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! A single read for an integer-valued polynomial. All rational
coefficients occur inside this geometric calculation. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Polynomial
namespace UniformDigits.BinomialRead
variable {R L X : Type} [CommRing R] [Algebra ℚ R]
    {T : Bose R L X} {u : Signal R L X} {A B : Pair}

/-- Specialize a polynomial on the signal for each value of the old label. -/
def atSignal (P : Polynomial ℚ) (u : Signal R L X) : Signal R L X :=
  fun l => aeval (u l) P

/-- All active degrees must pay at least the requested intercept. -/
lemma power_at (P : Polynomial ℚ) (tap : T.Taps u A) (b : ℝ)
    (ok : ∀ i ∈ P.support, b ≤ (i:ℝ)*A.b) :
    T.Taps (atSignal P u) ⟨A.site,b⟩ := by
  have e : atSignal P u = ∑ i ∈ P.support, (algebraMap ℚ R (P.coeff i)) • u ^ i := by
    funext l
    unfold atSignal
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Finset.sum_apply,
      Pi.smul_apply, Pi.pow_apply]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ R (MvPolynomial X R)]
  rw [e]
  exact .sum fun i hi => ((tap.pow i).lower (ok i hi)).smul _

lemma head_at (P : Polynomial ℚ) {k : ℕ} (deg : P.natDegree ≤ k)
    (tap : T.Taps u A) (h : A.b ≤ 0) :
    T.Taps (atSignal P u) ⟨A.site,(k:ℝ)*A.b⟩ :=
  power_at P tap _ fun _i hi => mul_le_mul_of_nonpos_right
    (Nat.cast_le.mpr ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans deg)) h

lemma tail_at (P : Polynomial ℚ) (zero : P.coeff 0 = 0)
    (tap : T.Taps u B) (h : 0 ≤ B.b) :
    T.Taps (atSignal P u) B := by
  refine power_at P tap B.b ?_
  intro i hi
  have hn : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr fun e => mem_support_iff.mp hi (e ▸ zero)
  exact le_mul_of_one_le_left h (Nat.one_le_cast.mpr hn)

def intSig (z : L → ℤ) : Signal R L X := Signal.C (fun l => (z l:R))

lemma split_taps [Finite L] (z : L → ℤ) {k : ℕ} (head : T.Taps (intSig z + u) A)
    (tail : T.Taps u B) (loc : T.label.center.Holds B.site z)
    (ha : A.b ≤ 0) (hb : 0 ≤ B.b) :
    ∃ G H, T.Taps G ⟨A.site,(k:ℝ)*A.b⟩ ∧ T.Taps H B ∧
      G - H = intSig (fun l => Ring.choose (z l) k) := by
  let C (i : ℕ) := intSig (X:=X) (R:=R) (fun l => Ring.choose (z l) (k-i))
  have tap (i) (hi : i ∈ Finset.Icc 1 k) : T.Taps (C i * atSignal (poly i) u) B := by
    have coeff : T.Taps (C i) ⟨B.site,0⟩ :=
      .holds (loc.map (fun x : ℤ => ((Ring.choose x (k-i):ℤ):R)))
    have p := tail_at _ (poly_zero (Finset.mem_Icc.mp hi).1) tail hb
    simpa using coeff.mul p
  have eq : atSignal (poly k) (intSig z + u) -
      ∑ i ∈ Finset.Icc 1 k, C i * atSignal (poly i) u =
      intSig (fun l => Ring.choose (z l) k) := by
    funext l
    simp only [atSignal,C,intSig,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
      Signal.C_apply,Finset.sum_apply,map_intCast]
    exact split (z l) k (u l)
  exact ⟨_,_,head_at _ (poly_degree k) head ha,.sum tap,eq⟩

end UniformDigits.BinomialRead
end
