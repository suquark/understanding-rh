import RH.Primes.Witnesses.BinaryMomentExplicit

/-! The returned list is indexed by every complete bin, in order.
Count failures as actual absent entries in that list. -/

open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk.Binary

theorem binAnswers_count {J t : ℕ} (e : Fin (C J t) → ℤ) {ε : ℚ} (hε : 0 < ε) :
    (binAnswers J t e ε hε).length = binCount ε hε t ∧
    (binAnswers J t e ε hε).count none = (binFailures J t e ε hε).card := by
  constructor
  · simp [binAnswers]
  · have cnt := (show (List.range (binCount ε hε t)).Nodup from List.nodup_range).card_eq_countP
      (P := fun j => binWitness J t e ε j = none)
    rw [List.toFinset_range] at cnt
    rw [binAnswers,List.count_eq_countP,List.countP_map,binFailures,cnt]
    congr 1
    funext j
    simp
    cases binWitness J t e ε j <;> rfl

/-- One formula for the exponent, with no invocation of the search
procedure in either data output. The last two assertions distinguish a
failed closed interval from the first successful rational probe. -/
theorem explicit_prime_bins
    (checks : ∀ J : ℕ, 100000 ≤ J → ∀ t,
      UniformDigits.OneParameters.threshold J ≤ t → checkScale J t = true)
    (ε : ℚ) (hε : 0 < ε) (half : ε < 1/2) (N : ℕ) :
    let J := requestedJ ε
    let t := requestedA ε N
    let K := binCount ε hε t
    N < explicitX ε N ∧
    (explicitX ε N:ℝ) ^ (1 / (2*(J:ℝ)+100)) = b t ∧
    (∀ j : ℕ, j < K ↔ (1+ε)^(j+1) ≤ (b t:ℚ)) ∧
    ∀ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) →
      let answers := explicitAnswers ε hε N e
      answers.length = K ∧ (answers.count none:ℚ) < ε*K ∧
      ∀ j < K, (answers[j]? = some none ↔
          ∀ x ∈ Set.Icc ((1+(ε:ℝ))^j) ((1+(ε:ℝ))^(j+1)), ¬ Pass (m J t) (selected J t e x)) ∧
        ∀ s : ℚ, answers[j]? = some (some s) →
          (1+ε)^j ≤ s ∧ s ≤ (1+ε)^(j+1) ∧
          (∀ p : Nat.Primes, p ∈ selected J t e s ↔
            ∃ i, (2:ℝ)^(e i)*z J t i.val < (s:ℝ)*p.val/explicitX ε N ∧
              (s:ℝ)*p.val/explicitX ε N ≤ (2:ℝ)^(e i)*z J t (i.val+1)) ∧
          ∑ p ∈ selected J t e s, dLog p < log 2 + (explicitX ε N:ℝ) ^ (-(1:ℝ)/2+ε) := by
  intro J t K
  rw [explicitX_eq]
  have lo : requestedA ε N ≤ t := le_rfl
  have ht : 1 ≤ t := requestedA_pos ε N
  have hb : 1 < b t := ht.trans_lt Nat.lt_two_pow_self
  have big : (2000*J)^2 ≤ b t := by
    have hl : 2000 ≤ J := le_trans (by decide : 2000 ≤ 100000) (requestedJ_ge ε)
    have hd := requested_start hε half N
    have hj : J ≤ 2^(t/16) := (input (requestedJ_ge ε) hd).room
    calc
      _ ≤ ((2:ℕ)^(t/16) * 2^(t/16))^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul (hl.trans hj) hj) _
      _ ≤ b t := by
        rw [← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (t/16 + t/16)*2 ≤ t)
  have ok : checkScale J t = true := checks _ (requestedJ_ge ε) _ (requested_start hε half N)
  refine ⟨requested_gt lo J,binary_radius hb J,fun _ => binCount_iff hε,?_⟩
  intro e he answers
  obtain ⟨len,cnt⟩ := binAnswers_count e hε
  refine ⟨len,?_,?_⟩
  · change ((binAnswers J t e ε hε).count none:ℚ) < ε*K
    rw [cnt]
    exact fraction_of_failures hε half lo (requestedJ_ge ε) ok he
  · intro j hj
    have result : answers[j]? = some (binWitness J t e ε j) := binAnswers_get e hε hj
    rw [result,Option.some.injEq]
    exact ⟨binWitness_none e hε hj, fun s found =>
      binWitness_good hε (le_refl J) hb big he (Option.some.inj found)⟩

end Disk.Binary
