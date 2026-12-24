module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Defs
public import RH.Coefficients.Sectors.Defs

/-!
# Coefficients and scores of a Bose system

At scale `t`, `graded` combines the score with the coefficients
of the product of the requested tap powers.
`Family.bose` uses this graded array after mapping the coefficients
to the priced field.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X : Type} [CommRing R] [Field K] (T : Bose R L X)

/-- Score at given degrees: summed intercepts (negative on rows),
divided by scale `t` to get physical units. -/
def score (t : ℝ) : Deg X T.I →+ ℝ where
  toFun d :=
    (d.2.sum (fun i n => (n : ℝ) * (T.loc i).b) -
      d.1.sum (fun x n => (n : ℝ) * (T.row x).b)) / t
  map_zero' := by simp
  map_add' d e := by
    rw [Prod.fst_add, Prod.snd_add, Finsupp.sum_add_index', Finsupp.sum_add_index']
    · rw [← add_div]
      congr 1; abel
    all_goals simp [add_mul]

/-- Product of powers requested at taps. -/
def powers (d : T.I →₀ ℕ) : Signal R L X :=
  d.prod fun i n => T.tap i ^ n

/-- The underlying graded array, over the system's coefficient ring. -/
def graded (t : ℝ) : Graded R L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff l d := (T.powers d.2 l).coeff d.1

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
