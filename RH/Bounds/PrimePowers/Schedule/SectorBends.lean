module
public import RH.Prices.Places.Sensors.SectorIndex
public import RH.Prices.Places.Profiles.OffsetLineage
public import RH.Prices.Places.Slopes.OffsetGain
import all RH.Bounds.PrimePowers.Sector.SectorNumbered

/-! A sensor uses a finite list of positions and a rational slope at
each position. Every point supplies one affine line. The
distinguished descending row is omitted from the secondary list. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Gain
namespace ExactPrice.Offset

structure Roster {R L : Type} (S : Sensors R L) where
  slopes : Slopes.Family S
  order : IndexOrder S

namespace Roster
variable {L R : Type} {S T : Sensors R L}

def append (a : Roster S) (b : Roster T) : Roster (S ++ T) :=
  ⟨Slopes.append a.slopes b.slopes,a.order.append b.order⟩

def lower (a : Roster S) (x : S.I → ℝ) : Roster (S.lower x) :=
  ⟨Slopes.reduce a.slopes x,a.order.lower x⟩

end Roster

namespace Enumerate
def exceptAt {X : Type} (a : Labels X) (x : X) : Labels {y : X // y ≠ x} := by
  letI := a.eq
  refine ⟨a.all.filterMap (fun y => if h : y ≠ x then some ⟨y,h⟩ else none),?_,inferInstance⟩
  intro y
  exact List.mem_filterMap.mpr ⟨y.val,a.cover _,dite_eq_left y.property⟩
end Enumerate

structure BranchOrder (t : Tent) where
  heads : Labels t.I
  sides : Labels t.J

namespace BranchOrder
open Enumerate
variable {t : Tent} {d u peak ρ ε : ℝ}

def lift {η : ℝ} {b : Bend} {θ}
    (h : b.Valid d u ρ η θ)
    (hhead : ∀ i, (t.head i).b + η ≤ 0)
    (htail : ∀ j, (t.branch j).a + η ≤ 0)
    (a : BranchOrder t) (steps : Labels b.I) :
    BranchOrder (realize h hhead htail).val where
  heads := a.heads.pair steps
  sides := exceptAt ((option a.sides).pair steps) (none,b.main)

end BranchOrder
end ExactPrice.Offset
end

noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Gain
namespace ExactPrice.Offset.BranchOrder
open Enumerate

set_option maxHeartbeats 450000 in
def grid {N : ℕ}
    {t : Tent} {d u peak ρ ε : ℝ}
    (hp : 0 < peak) (hρ : 0 < ρ) (hε : 0 < ε)
    (h : t.Window d u peak) (fine : (u-d)/(N+1:ℝ) < d*ρ/2)
    (a : BranchOrder t) (θ : Fin (N+2) → ℝ) :
    BranchOrder ((grid_perturb (N:=N) hp hρ (half_pos hε) h fine).tent θ) := by
  simp only [grid_perturb,SlopeStep.unpair]
  exact lift (b:=Bend.grid N d u (SlopeStep.height t d u peak (ε/2))) _ _ _ a
    (Labels.fin (N+2))

end ExactPrice.Offset.BranchOrder
end
