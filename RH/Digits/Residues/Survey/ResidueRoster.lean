module
public import RH.Digits.Residues.Survey.ResidueList
public import RH.Prices.Places.Sensors.SectorRawRoster

/-! For the main sensor table the raw integer factors and sites are
already supplied by the list used at all primes. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Graded
open NumberField Certified OneTarget SectorSchema SectorSchema.LinearRow
namespace ExactPrice.Offset.Sites

def horizontal (q : ℚ) : Watch.Grid := ![q,0]

theorem horizontal_eq (q : ℚ) : ExactSites.point (horizontal q) = (q:ℝ) • axis := by
  ext d
  fin_cases d <;> simp [horizontal,axis,ExactSites.point]

end ExactPrice.Offset.Sites
namespace ExactPrice.Offset.Roster

variable {L : Type} {S : Sensors (𝓞 ℚ) L} (a : Roster S) (D : Data L)
    (V : View Plane L)

theorem fits (t : ℝ) (printed : DigitLabels.Shows D.cols V.center) :
    SectorSchema.Raw.Fits (S.bose V) t (a.raw D) := by
  refine ⟨printed,term_ok S V,fun x => ?_,fun i => ?_⟩
  · rcases x with e|⟨j,k⟩
    · exact e.elim
    · exact (Sites.horizontal_eq _).trans (congrArg (fun z : ℝ => z • axis) (a.slopes j).row_eq)
  · rcases i with e|⟨j,k|⟨_,k⟩⟩
    · exact e.elim
    · exact (Sites.horizontal_eq _).trans (congrArg (fun z : ℝ => z • axis) ((a.slopes j).head_eq _))
    · exact (Sites.horizontal_eq _).trans (congrArg (fun z : ℝ => z • axis) ((a.slopes j).side_eq _))

end ExactPrice.Offset.Roster
end
