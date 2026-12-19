module
public import RH.Bounds.Stage.StageRoot
public import RH.Prices.Places.Profiles.OffsetLineage
import all RH.Bounds.PrimePowers.Sector.SectorNumbered
import all RH.Bounds.PrimePowers.Low.Net
import all RH.Bounds.PrimePowers.Low.Near

/-! Low sensors use the sorted rational centers of their intervals.
The steepness is the destination speed divided by the grid spacing. -/
public section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation LowSensors
open NumberField Primes
namespace ExactPrice.Temperatures
open Offset

@[expose] def low (h v : ℚ) (D : Finset (ℚ × ℚ)) (j : ℕ) : Height :=
  let a := Mesh.centers h D
  let y := if hj : j < a.card then a.orderEmbOfFin rfl ⟨j,hj⟩ else 0
  ⟨1,v/h*y⟩

variable (r : Resolution) {B : Band} {h v : ℚ} {D : Finset (ℚ × ℚ)}
    (ed : B.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    (eh : (h:ℝ) = r.η)

def index (j : r.Index B) : ℕ :=
  (show Fin (r.nodes B).card from j).val

include ed eh in
theorem low_ok {x : ℝ} (hv : (v:ℝ) = x) (hx : 0 < x) (j : r.Index B) :
    (low h v D (index r j)).Matches (r.tent hx j) := by
  let e : Fin (Mesh.centers h D).card ≃ r.Index B := finCongr (r.node_count ed eh)
  let k := e.symm j
  have center := Enumerate.center_slot r ed eh k
  change r.center (e (e.symm j)) = _ at center
  rw [e.apply_symm_apply] at center
  unfold Resolution.tent
  refine ⟨Straight.near _ _ _,one_pos,?_⟩
  change (x / r.η * r.center j)^1 = _
  rw [pow_one,center]
  have mem : index r j < (Mesh.centers h D).card := k.isLt
  simp only [low,dite_eq_left mem,Rat.cast_mul,Rat.cast_div,eh,hv]
  rfl

variable {Q : DigitPrime ℚ} {ι L : Type} [Fintype ι] {G : Band}
    {a : ι → Low Q L} (p : LowPoints G a)

def from_low (step : ℚ) (D : Finset (ℚ × ℚ)) (j : (r.sensors a).I) : Height :=
  low step (p.speed j.1) (p.digitsAt D j.1) (index r j.2)

theorem from_low_ok {eta : ℚ} (he : (eta:ℝ) = r.η)
    (D : Finset (ℚ × ℚ)) (e : G.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    (j : (r.sensors a).I) :
    (from_low r p eta D j).Matches ((r.sensors a).tent j) :=
  low_ok r (p.digits_ok D e j.1) he (p.height j.1) (a j.1).v_pos j.2

end ExactPrice.Temperatures
end
