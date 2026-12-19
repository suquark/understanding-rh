module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Primes.Bands.Band
public import RH.Primes.Bands.FrobAPI

/-!
# Assigning places and tags at a surplus

A prime in the first band has multiplicity m. A prime in the second
has multiplicity one. The bands are disjoint and use the same weight.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

private lemma accounting (B : Band) (x : ℝ) (tag : Nat.Primes → ℕ) (n : ℕ)
    (h : ∀ p ∈ B.primes x, tag p = n) :
    ∑ p ∈ B.primes x, tag p * dLog p = n * B.weight x dLog := by
  rw [Band.weight,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => by rw [h p hp]

private lemma rational_away (bad : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ y : ℚ, (y : ℝ) ∈ Set.Ioo a b ∧ (y : ℝ) ∉ bad := by
  induction bad using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨y,hl,hr⟩ := exists_rat_btwn hab
    exact ⟨y,⟨hl,hr⟩,by simp⟩
  | @insert p t _ ih =>
    rcases lt_or_ge a p with hp | hp
    · obtain ⟨y,hy,hm⟩ := ih (lt_min hab hp)
      obtain ⟨hr,he⟩ := lt_min_iff.mp hy.2
      exact ⟨y,⟨hy.1,hr⟩,by simp [hm,he.ne]⟩
    · obtain ⟨y,hy,hm⟩ := ih hab
      exact ⟨y,hy,by simp [hm,(hp.trans_lt hy.1).ne']⟩

open Real in
private lemma away_from_ends (E : Finset ℝ) {l u c ρ : ℝ} (hl : 0 < l) (hu : l < u)
    (hc : c ∈ Set.Icc l u) (hρ : 0 < ρ) :
    ∃ y : ℚ, (y : ℝ) ∈ Set.Icc l u ∧ |log c - log y| < ρ ∧
      ∀ p : ℕ, 0 < p → (y : ℝ) * p ∉ E := by
  have h := hl.trans_le hc.1
  have lo : exp (log c - ρ) < c := by
    rw [← Real.log_lt_log_iff (exp_pos _) h,log_exp]
    linarith
  have hi : c < exp (log c + ρ) := by
    rw [← Real.log_lt_log_iff h (exp_pos _),log_exp]
    linarith
  let bad : Finset ℝ := E.biUnion fun e =>
    (Finset.range (⌈e / l⌉₊ + 1)).image fun p : ℕ => e / p
  obtain ⟨y,hy,hm⟩ := rational_away bad (show
      max l (exp (log c - ρ)) < min u (exp (log c + ρ)) from
    max_lt (lt_min hu (hc.1.trans_lt hi)) (lt_min (lo.trans_le hc.2) (lo.trans hi)))
  obtain ⟨yl,yl'⟩ := max_lt_iff.mp hy.1
  obtain ⟨yu,yu'⟩ := lt_min_iff.mp hy.2
  have yp := hl.trans yl
  refine ⟨y,⟨yl.le,yu.le⟩,?_,?_⟩
  · rw [← Real.log_lt_log_iff (exp_pos _) yp,log_exp] at yl'
    rw [← Real.log_lt_log_iff yp (exp_pos _),log_exp] at yu'
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · intro p hpos hp
    have pp : 0 < (p : ℝ) := by exact_mod_cast hpos
    have pn : p ≤ ⌈(y : ℝ) * p / l⌉₊ := by
      exact_mod_cast ((le_div_iff₀' hl).mpr
        (mul_le_mul_of_nonneg_right yl.le pp.le)).trans (Nat.le_ceil _)
    apply hm
    exact Finset.mem_biUnion.mpr ⟨_,hp,Finset.mem_image.mpr
      ⟨p,Finset.mem_range.mpr (Nat.lt_succ_of_le pn),mul_div_cancel_right₀ _ pp.ne'⟩⟩

/-- Pick a rational centre close enough to c for a certificate on its neighbourhood.
No scaled positive integer hits an endpoint. Both inward roundings are strict.
Account for all places at this same centre with the two prescribed tags. -/
public lemma split_primes (core boost : Band) (m : ℕ)
    {l u c ρ : ℝ} (hl : 0 < l) (hu : l < u) (hc : c ∈ Set.Icc l u) (hρ : 0 < ρ)
    (disjoint : ∀ x ∈ Set.Icc l u, Disjoint (core.primes x) (boost.primes x)) :
    ∃ y : ℚ, (y : ℝ) ∈ Set.Icc l u ∧ |Real.log c - Real.log y| < ρ ∧
      (∀ n : ℕ, 0 < n → ∀ i ∈ core.intervals ∪ boost.intervals,
        (y : ℝ) * n ≠ i.1 ∧ (y : ℝ) * n ≠ i.2) ∧
      let main := core.primes y
      let aux := boost.primes y
      (∑ p ∈ main ∪ aux, ((if p ∈ main then m else 1 : ℕ):ℝ) * dLog p) =
        m * core.weight y dLog + boost.weight y dLog := by
  let E : Finset ℝ := (core.intervals ∪ boost.intervals).biUnion fun i => {i.1,i.2}
  obtain ⟨y,hy,close,safe⟩ := away_from_ends E hl hu hc hρ
  refine ⟨y,hy,close,?_,?_⟩
  · intro p hp i hi
    exact ⟨fun e => safe p hp (Finset.mem_biUnion.mpr ⟨i,hi,by simp [e]⟩),
      fun e => safe p hp (Finset.mem_biUnion.mpr ⟨i,hi,by simp [e]⟩)⟩
  let x : ℝ := y
  have hd := disjoint x hy
  let main := core.primes x
  let aux := boost.primes x
  let tag (p : Nat.Primes) := if p ∈ main then m else 1
  have hm : ∀ p ∈ main, tag p = m := fun _ hp => ite_eq_left hp
  have h1 : ∀ p ∈ aux, tag p = 1 :=
    fun _ hp => ite_eq_right (fun h => Finset.disjoint_left.mp hd h hp)
  change (∑ p ∈ main ∪ aux, tag p * dLog p) = _
  rw [Finset.sum_union hd, accounting core x tag m hm,
    accounting boost x tag 1 h1,Nat.cast_one,one_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
