module
public import RH.Prices.Places.Sensors.SectorRawRoster

/-! Each finite list is indexed by an integer bound on total degree. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Graded
open NumberField Certified SectorSchema SectorSchema.LinearRow
namespace ExactPrice.Offset.Roster

variable {L : Type} {S : Sensors (𝓞 ℚ) L} (a : Roster S)

abbrev Index (S : Sensors (𝓞 ℚ) L) := Σ _ : ℕ, Deg (Rows S) (Taps S)

def cutoff (w : Index S) :=
  letI := a.order.rows.eq
  letI := a.order.taps.eq
  Scan.cut a.order.rows.all a.order.taps.all w

end ExactPrice.Offset.Roster
end
