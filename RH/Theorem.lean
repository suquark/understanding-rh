import RH.IntegerTest.Arithmetic
import RH.Analysis.FromIntegerTest

/-! The arithmetic construction proves the hypothesis of the analytic implication. -/
namespace ResidueGrowth.Grid

theorem arithmetic_checks : AllNatural := by
  intro j hj A ha
  exact (exact_test j A).mpr (from_rows hj ha _)

theorem via_integer_test : RiemannHypothesis := integer_check_suffices arithmetic_checks

end ResidueGrowth.Grid
