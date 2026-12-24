import RH.Geometry.Reflection.Lanes.CommBase
import RH.Geometry.Width.Axis
import RH.Geometry.Width.Width
import RH.Geometry.Reflection.Lanes.ExplicitGroupWidth

/-! At the two independent output wires the prices add. A new wire
from the lower point to either end of the horizontal segment costs
at most Y + η/2 per bit when Yη equals the squared half-length. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror
open PriceDescent.Window Filter Real
open scoped Classical
namespace BinaryExplicit.Comm

variable {Ω : Type*} {G : Filter Ω} {E Y η : ℝ}

theorem wire_price (J : Ice G (ZMod 2)) (p q : Plane) (I : Type) [Finite I] [Nonempty I] :
    ∀ᶠ u in G, J.score u (Raw.edge (ZMod 2) p q I).obj = dist p q * bits I := by
  filter_upwards [J.channel p q I] with u h
  rw [J.score_pos u (Raw.edge_ne _ _ _ _)]
  change J.val u (link (ZMod 2) p q I) / Real.log 2 = _
  rw [h,bits,logb,mul_div_assoc]

theorem horizontal (he : 0 < E) : dist (left E) (right E) = 6 * E := by
  have eq : dist (left E) (right E) ^ 2 = (6*E)^2 := by
    rw [dist_eq_norm,plane_norm_sq]
    simp [left,right]
    ring
  nlinarith only [eq,he,dist_nonneg (x:=left E) (y:=right E)]

theorem vertical (he : 0 < E) (hy : 0 < Y) : dist (foot Y) (E • tip) = Y + E := by
  have eq : dist (foot Y) (E • tip) ^ 2 = (Y+E)^2 := by
    rw [dist_eq_norm,plane_norm_sq]
    simp [foot,tip]
    ring
  nlinarith only [eq,he,hy,dist_nonneg (x:=foot Y) (y:=E • tip)]

private theorem slant {d : ℝ} (hη : 0 < η)
    (eq : d^2 = (3*E)^2 + (9*E^2/η)^2) :
    d ≤ 9*E^2/η + η/2 := by
  have cross : 9 * E^2 / η * η = 9 * E^2 := div_mul_cancel₀ _ hη.ne'
  exact le_of_sq_le_sq (by nlinarith only [eq,cross,sq_nonneg η]) (by positivity)

theorem to_left (_he : 0 < E) (hη : 0 < η) :
    dist (foot (9*E^2/η)) (left E) ≤ 9*E^2/η + η/2 := by
  apply slant hη
  rw [dist_eq_norm,plane_norm_sq]
  simp [foot,left]

theorem to_right (_he : 0 < E) (hη : 0 < η) :
    dist (foot (9*E^2/η)) (right E) ≤ 9*E^2/η + η/2 := by
  apply slant hη
  rw [dist_eq_norm,plane_norm_sq]
  simp [foot,right]

theorem goal_price (J : Ice G K) (he : 0 < E) (hy : 0 < Y) (X : Type)
    [Fintype X] [DecidableEq X] [Nonempty X] :
    ∀ᶠ u in G, J.score u (goal E Y X) = 6*E*bits (Half X) + (Y+E)*bits X := by
  filter_upwards [J.score_mul (Raw.edge_ne K (left E) (right E) (Half X))
    (Raw.edge_ne K (foot Y) (E • tip) X),wire_price J (left E) (right E) (Half X),
    wire_price J (foot Y) (E • tip) X] with u h a b
  rw [goal,h,a,b,horizontal he,vertical he hy]

theorem fee (he : 0 < E) (hy : 0 < Y) :
    Flat.width (insert (foot Y) (axis E)) ≤ 6*E+Y := by
  have length : ‖foot Y‖ = Y := by
    have eq : ‖foot Y‖^2 = Y^2 := by simp [plane_norm_sq,foot]
    nlinarith only [eq,hy,norm_nonneg (foot Y)]
  have h := Cell.width_sup_le (Cell.seg (foot Y)) (Cell.hull (axis E))
  rw [← Cell.hull_insert, Cell.width_seg, length, Cell.width_hull_of_zero_mem (by simp [axis]),
    Cell.width_hull_of_zero_mem (by simp [axis]), axis_width he, add_comm] at h
  exact h

end BinaryExplicit.Comm
