-- Modified for the v2 source cleanup. See NOTICE.
import RH.RampInteger
import RH.Primes.Witnesses.BinaryMomentExplicitOrdinary

/-! The fixed starting index already works. The conclusion about the
reported rational prime sets uses the actual integer comparison and the
first returned probe on each closed bin. -/

open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk.Binary

/-- Given the error and the lower cutoff, compute X first. For every legal
shift assignment, each present entry in the list gives the first passing
probe, with exact agreement between the rational list and all real cells. -/
theorem shifted_prime_bins (ε : ℚ) (hε : 0 < ε) (half : ε < 1/2) (N : ℕ) :
    let J := requestedJ ε
    let t := requestedA ε N
    let n := explicitX ε N
    N < n ∧ ∀ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) →
      let answers := explicitAnswers ε hε N e
      (answers.count none:ℚ) < ε*answers.length ∧
      (∀ j : ℕ, j < answers.length ↔ (1+(ε:ℝ))^(j+1) ≤
        (n:ℝ) ^ (1 / (2*(J:ℝ)+100))) ∧
      ∀ j < answers.length, (answers[j]? = some none ↔
          ∀ x ∈ Set.Icc ((1+(ε:ℝ))^j) ((1+(ε:ℝ))^(j+1)), ¬ Pass (m J t) (selected J t e x)) ∧
        ∀ s : ℚ, answers[j]? = some (some s) →
          let probes := probePoints (marks J t e) ((1+ε)^j) ((1+ε)^(j+1))
          let P := rationalPrimes J t e s
          (1+ε)^j ≤ s ∧ s ≤ (1+ε)^(j+1) ∧ s ∈ probes ∧ passAt J t e s = true ∧
          (∀ v ∈ probes, v < s → passAt J t e v = false) ∧
          (∀ p : Nat.Primes, p ∈ P ↔
            ∃ i, (2:ℝ)^(e i)*z J t i.val < (s:ℝ)*p.val/n ∧
              (s:ℝ)*p.val/n ≤ (2:ℝ)^(e i)*z J t (i.val+1)) ∧
          ∑ p ∈ P, dLog p < log 2 + (n:ℝ) ^ (-(1:ℝ)/2+ε) := by
  intro J t n
  obtain ⟨big,eq,bins,out⟩ := explicit_prime_bins (fun _ hj _ ht => RampSingleBand.checked_at hj ht) ε hε half N
  refine ⟨big,?_⟩
  intro e he answers
  obtain ⟨len,count,reply⟩ := out e he
  change answers.length = _ at len
  refine ⟨by rw [len]; exact count,?_,?_⟩
  · intro j
    rw [len,eq]
    exact_mod_cast bins j
  intro j hj
  have inside := hj.trans_eq len
  refine ⟨(reply j inside).1,?_⟩
  intro s found probes P
  obtain ⟨lo,hi,mem,mass⟩ := (reply j inside).2 s found
  have get : answers[j]? = some (binWitness J t e ε j) := binAnswers_get e hε inside
  have yes : binWitness J t e ε j = some s := Option.some.inj (get.symm.trans found)
  obtain ⟨probe,pass,first⟩ := firstWitness_iff.mp yes
  refine ⟨lo,hi,probe,(passAt_iff ..).mpr pass,?_,?_,?_⟩
  · exact fun v hv lt => Bool.eq_false_iff.mpr (fun good =>
      lt.not_ge (first v hv ((passAt_iff ..).mp good)))
  · rwa [show P = selected J t e s from rationalPrimes_ok ..]
  · rwa [show P = selected J t e s from rationalPrimes_ok ..]

/-- Ordinary dyadic intervals, obtained by choosing all shifts zero. -/
theorem ordinary_prime_bins (ε : ℚ) (hε : 0 < ε) (half : ε < 1/2) (N : ℕ) :
    let n := explicitX ε N
    let answers := explicitAnswers ε hε N (fun _ => 0)
    N < n ∧ (answers.count none:ℚ) < ε*answers.length ∧
    (∀ j : ℕ, j < answers.length ↔ (1+(ε:ℝ))^(j+1) ≤
      (n:ℝ) ^ (1 / (2*(requestedJ ε:ℝ)+100))) ∧
    ∀ j < answers.length, ∀ s : ℚ, answers[j]? = some (some s) →
      (1+ε)^j ≤ s ∧ s ≤ (1+ε)^(j+1) ∧
      (∑' p : Nat.Primes, if (n:ℝ) < (s:ℝ)*p.val ∧ (s:ℝ)*p.val ≤ 2*n then dLog p else 0) <
        log 2 + (n:ℝ) ^ (-(1:ℝ)/2+ε) :=
  explicit_unshifted (fun _ hj _ ht => RampSingleBand.checked_at hj ht) ε hε half N

end Disk.Binary
