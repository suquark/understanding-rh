import RH.RampMainSingle
import RH.RampWitness
import Lean.Util.FoldConsts
open Filter Real Set MeasureTheory Lean
noncomputable section

/-! The actual proof uses one rational dilation for all the degrees.
At this dilation a prefix depending only on arg a suffices. -/
namespace Disk.Binary

example (run : IntegerCriterion) {J : ℕ} (hJ : 100000 ≤ J)
    {α R : ℝ} {a : ℂ} (hα : 36 ≤ α * (primeDelta J)^2)
    (pole : PrimePoles.Pair α a R) : (J:ℝ)/(2*J+100) ≤ α * log ‖a‖ := integer_pole_bound run hJ hα pole

example {α c : ℝ} (ha : 0 < α) (hc : 0 < c) :
    IsLeast ((fun s : ℂ => ‖point α s‖) '' {s : ℂ | PrimeRadius.Eligible s})
      (PrimeRadius.radius α c) := (PrimeRadius.distance_formula ha hc).1

example {c : ℝ} (hc : 0 < c) :
    Tendsto (fun α : ℝ => α * log (PrimeRadius.radius α c)) atTop
      (nhds (sInf PrimeRadius.distances)) := PrimeRadius.radius_distance hc

example (run : IntegerCriterion) {J : ℕ} (hJ : 100000 ≤ J)
    {α : ℝ} (hα : 36 ≤ α * (primeDelta J)^2) :
    (J:ℝ)/(2*J+100) ≤ α * log (PrimeRadius.radius α (log 2)) := radius_bound run hJ hα

example (h : IntegerCriterion) : RiemannHypothesis := rh_of_integer h

example (run : IntegerCriterion) {J : ℕ} (hJ : 100000 ≤ J)
    {α κ : ℝ} (hα : 36 ≤ α * (primeDelta J)^2)
    (less : κ < (J:ℝ)/(2*J+100)) :
    ∀ᶠ t : ℕ in atTop, ∃ s : ℚ, 0 < s ∧
      log (s:ℝ) ∈ Icc (Nat.sqrt (t/C₀)*cap) (2*(Nat.sqrt (t/C₀)*cap)) ∧
      ∀ j : Fin (Nat.sqrt (t/C₀)),
        primeSum α (log 2) (log s) (⌊α*T J t⌋₊+j.val) - log 2 ≤ 2*exp (-κ*T J t) :=
  blocks_of_integer run hJ hα less

example {J : ℕ} {α κ R : ℝ} {a : ℂ}
    (h : ∃ᶠ t : ℕ in atTop, BlockAt J α κ t)
    (h4 : 4 ≤ α) (pole : PrimePoles.Pair α a R) : κ ≤ α * log ‖a‖ :=
  pole_bound_block h h4 pole

example {a : ℂ} (ha : 1 < a.re) (hi : 0 < a.im) :
    ∃ N : ℕ, ∀ φ : ℝ, ∃ j : Fin N, √2/2 ≤ cos (φ-j.val*a.arg) := degree_turn hi ha

section SampleChecks
open Finset
variable {J t r : ℕ} (e : Fin r → Fin (C J t) → ℤ) (l d : ℚ)

theorem jointSample_card :
    (insert l (insert d (univ.biUnion fun j => marks J t (e j)))).card ≤ 2*r*C J t*U J t+2 := by
  have h := (card_biUnion_le (s:=univ) (t:=fun j => marks J t (e j))).trans
    (sum_le_sum (fun j _ => raw_marks_card (e j)))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  refine (card_insert_le ..).trans ((Nat.add_le_add_right (card_insert_le ..) _).trans ?_)
  linarith only [h]

theorem jointSample_first {s : ℚ} (hs : jointSample J t r e l d = some s) :
    let E := insert l (insert d (univ.biUnion fun j => marks J t (e j)))
    IsLeast {x : ℚ | x ∈ E ∧ l ≤ x ∧ x ≤ d ∧ ∀ j, passAt J t (e j) x = true} s := by
  intro E
  let S := E.filter fun x => l ≤ x ∧ x ≤ d ∧ ∀ j, passAt J t (e j) x = true
  change (if h : S.Nonempty then some (S.min' h) else none) = _ at hs
  split at hs
  · rename_i ne
    cases Option.some.inj hs
    exact ⟨mem_filter.mp (S.min'_mem ne),fun x hx => S.min'_le x (mem_filter.mpr hx)⟩
  · contradiction

theorem jointSample_none : jointSample J t r e l d = none ↔
    ¬∃ x ∈ Set.Icc (l:ℝ) (d:ℝ), ∀ j, Pass (m J t) (selected J t (e j) x) := by
  let E := insert l (insert d (univ.biUnion fun j => marks J t (e j)))
  let S := E.filter fun x => l ≤ x ∧ x ≤ d ∧ ∀ j, passAt J t (e j) x = true
  constructor
  · rintro no ⟨x,hx,ok⟩
    rcases hx.1.eq_or_lt with h|h
    · subst x
      have ne : S.Nonempty := ⟨l,mem_filter.mpr ⟨mem_insert_self ..,le_rfl,Rat.cast_le.mp hx.2,
        fun j => (passAt_iff ..).mpr (ok j)⟩⟩
      cases ((show jointSample J t r e l d = some (S.min' ne) from dite_eq_left ne).symm.trans no)
    obtain ⟨_,yes,_⟩ := jointSample_ok e (show x ∈ Set.Ioc (l:ℝ) (d:ℝ) from ⟨h,hx.2⟩) ok
    cases (yes.symm.trans no)
  · intro no
    change (if h : S.Nonempty then some (S.min' h) else none) = _
    refine dite_eq_right ?_
    rintro ⟨s,hs⟩
    obtain ⟨_,a,b,p⟩ := mem_filter.mp hs
    exact no ⟨s,⟨Rat.cast_le.mpr a,Rat.cast_le.mpr b⟩,fun j => (passAt_iff ..).mp (p j)⟩

#print axioms jointSample_card
#print axioms jointSample_first
#print axioms jointSample_none
end SampleChecks

run_cmd do
  let env ← getEnv
  for (name,uses) in [
    (``blockSize,[``Nat.sqrt,``C₀]),
    (``jointSample,[``marks,``passAt,``Finset.min']),
    (``jointSample_ok,[``selected_on_gap_of,``gaps_cover]),
    (``Mix.common_choice,[``Mix.compare,``Mix.round_samples,``Disk.subprob]),
    (``Mix.compare,[``Mix.drop_total,``Mix.drop_majorant]),
    (``Mix.drop_total,[``Disk.subprob]),
    (``Mix.round_samples,[``Mix.round_finite]),
    (``moment_vector,[``smooth_window,``Mix.common_choice]),
    (``degree_block_at,[``moment_vector,``jointSample_ok]),
    (``blocks_of_integer,[``checkScale_sound,``degree_block_at,``blockSize_room]),
    (``PrimePoles.translated_bound,[``PrimePoles.FirstCircle.suppression,``PrimePoles.Pair.analytic_rest]),
    (``pole_bound_block,[``degree_turn,``pole_bound_samples]),
    (``integer_pole_bound,[``pole_bound_block,``blocks_of_integer])] do
    let some d := env.find? name | throwError "missing {name}"
    let some proof := d.value? (allowOpaque := true) | throwError "missing body of {name}"
    for dep in uses do
      unless proof.getUsedConstantsAsSet.contains dep do throwError "{name} must use {dep}"
      logInfo m!"{name} uses {dep}"

#print axioms blocks_of_integer
#print axioms pole_bound_block
#print axioms radius_bound
#print axioms rh_of_integer

end Disk.Binary
