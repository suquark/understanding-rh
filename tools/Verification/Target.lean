import RH.Theorem

/-! Check the actual type against its expanded mathematical statement. -/
open ResidueGrowth.Grid

example : RiemannHypothesis =
    (∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2) := rfl

example (s : ℂ) (hz : riemannZeta s = 0)
    (hnt : ¬∃ n : ℕ, s = -2 * (n + 1)) (hs : s ≠ 1) :
    s.re = 1 / 2 :=
  via_integer_test s hz hnt hs

example : AllNatural =
    (∀ j, 100000 ≤ j → ∀ A, 0 < A → naturalTest j A = true) := rfl

#check arithmetic_checks
#check integer_check_suffices
#check via_integer_test
#print axioms arithmetic_checks
#print axioms integer_check_suffices
#print RiemannHypothesis
#print axioms via_integer_test
