module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bands

Finite unions of nondegenerate closed intervals in the positive reals, with a chosen
partition into intervals (allowed to touch at endpoints). These are used for the
regular bands of Definition a:regular and as frequency sets of low signals.
-/

@[expose] public section

open Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- A band, with its partition. -/
structure Band where
  intervals : Finset (ℝ × ℝ)
  pos : ∀ i ∈ intervals, 0 < i.1
  lt : ∀ i ∈ intervals, i.1 < i.2
  separated : ∀ i ∈ intervals, ∀ j ∈ intervals, i ≠ j → i.2 ≤ j.1 ∨ j.2 ≤ i.1

namespace Band

/-- A shared endpoint and coincident integer intervals each contribute a prime once. -/
def scan (D : Finset (ℕ × ℕ)) : Finset Nat.Primes :=
  D.biUnion fun r => (Finset.Icc r.1 r.2).subtype Nat.Prime

noncomputable section
variable (B : Band)

/-- Underlying set, union of the closed intervals. -/
def carrier : Set ℝ := ⋃ i ∈ B.intervals, Icc i.1 i.2

/-- Number of intervals in the partition. -/
def card : ℕ := B.intervals.card

/-- Length in log coordinates. -/
def logLength : ℝ := ∑ i ∈ B.intervals, (Real.log i.2 - Real.log i.1)

/-- The closed intervals cover all positive numbers up to dilation by powers of `r`. -/
def Covers (r : ℝ) : Prop := ∀ x : ℝ, 0 < x → ∃ n : ℤ, x * r ^ n ∈ B.carrier

/-- Fundamental band: covering + exact logarithmic length. -/
structure Fundamental (r : ℝ) : Prop where
  covers : B.Covers r
  length : B.logLength = Real.log r

lemma mem_carrier {x : ℝ} : x ∈ B.carrier ↔ ∃ i ∈ B.intervals, x ∈ Icc i.1 i.2 := by
  simp only [carrier, mem_iUnion, exists_prop]

lemma interval_subset {i} (hi : i ∈ B.intervals) : Icc i.1 i.2 ⊆ B.carrier :=
  fun _ hx ↦ B.mem_carrier.mpr ⟨i, hi, hx⟩

lemma pos_of_mem {x} (hx : x ∈ B.carrier) : 0 < x := by
  obtain ⟨i, hi, h⟩ := B.mem_carrier.mp hx
  exact (B.pos i hi).trans_le h.1

lemma isCompact : IsCompact B.carrier :=
  B.intervals.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc

/-- Round both endpoints inwards, retaining integer endpoints. -/
def ranges (s : ℝ) : Finset (ℕ × ℕ) :=
  B.intervals.image fun r => (⌈r.1 / s⌉₊, ⌊r.2 / s⌋₊)

def primes (s : ℝ) : Finset Nat.Primes := scan (B.ranges s)

lemma mem_primes {s : ℝ} {p : Nat.Primes} :
    p ∈ B.primes s ↔ s * p.val ∈ B.carrier := by
  erw [primes,scan,ranges,Finset.image_biUnion,Finset.mem_biUnion,mem_carrier]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  erw [Finset.mem_subtype,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff' p.property.ne_zero]
  by_cases hs : 0 < s
  · exact and_congr (div_le_iff₀' hs) (le_div_iff₀' hs)
  · have h := not_lt.mp hs
    have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    have hl := B.pos r hr
    have hu := hl.trans (B.lt r hr)
    exact iff_of_false
      (fun hx => hp.not_ge (hx.2.trans (div_nonpos_of_nonneg_of_nonpos hu.le h)))
      (fun hx => hl.not_ge (hx.1.trans (mul_nonpos_of_nonpos_of_nonneg h hp.le)))

/-- Total prime weight in band at scale `s`. -/
def weight (s : ℝ) (w : Nat.Primes → ℝ) : ℝ := ∑ p ∈ B.primes s, w p

end
end Band

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
