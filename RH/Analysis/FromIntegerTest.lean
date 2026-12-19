import RH.Analysis.Poles.PrimePoleBound
import RH.Analysis.Poles.NearestRH
import RH.Analysis.Translations.SignalBound

/-! From an upper bound at a selected translation of each averaging window
to the exclusion of zeta zeros off the critical line. -/
namespace ResidueGrowth.Grid

theorem integer_check_suffices (test : AllNatural) : RiemannHypothesis :=
  Disk.rh_of_nearest (Disk.nearest_of_wave test Disk.PrimePoles.translated_bound)

end ResidueGrowth.Grid
