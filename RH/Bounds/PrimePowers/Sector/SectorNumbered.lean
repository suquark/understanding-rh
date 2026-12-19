module
import RH.Prices.Places.Sensors.SectorIndex
import RH.Digits.Recovery.Low.LowPoints
import all RH.Bounds.PrimePowers.Low.Near
import RH.Bounds.PrimePowers.High.Schedule
import RH.Bounds.PrimePowers.High.Install
import RH.Bounds.PrimePowers.Low.Reach
import all RH.Bounds.PrimePowers.High.Tents
import all RH.Bounds.PrimePowers.Low.Net

/-! Within each low, list the distinct centers in increasing order.
Installation appends a new block in batch order, then signal order. -/
section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels
open NumberField Primes LowSensors

namespace ExactPrice.Offset.Enumerate

def ascending {X : Type} [LinearOrder X] (d : Finset X) : Labels ↥d where
  all := d.attach.sort (· ≤ ·)
  cover _ :=  (Finset.mem_sort _).mpr (Finset.mem_attach _ _)
  eq := inferInstance

/-- Reading the kth real center gives the cast of the kth rational center.
No equality test on real numbers is needed in the list generator. -/
theorem center_slot (r : Resolution) {B : Band} {h : ℚ} {D : Finset (ℚ × ℚ)}
    (ed : B.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    (eh : (h:ℝ) = r.η) (k : Fin (Mesh.centers h D).card) :
    r.center (B:=B) (finCongr (r.node_count ed eh) k) =
      (((Mesh.centers h D).orderEmbOfFin rfl k : ℚ) : ℝ) := by
  let t := (Mesh.centers h D).orderEmbOfFin rfl
  let f := fun k => (r.nodes B).orderEmbOfFin rfl (finCongr (r.node_count ed eh) k)
  have hf : f = ⇑((r.nodes B).orderEmbOfFin (r.node_count ed eh).symm) := by
    apply Finset.orderEmbOfFin_unique
    · intro k
      exact Finset.orderEmbOfFin_mem ..
    · intro i j h
      exact ((r.nodes B).orderEmbOfFin rfl).strictMono (show _ < _ from h)
  have ht : (fun k => (t k : ℝ)) = ⇑((r.nodes B).orderEmbOfFin (r.node_count ed eh).symm) := by
    apply Finset.orderEmbOfFin_unique
    · intro k
      rw [r.nodes_printed ed eh]
      exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem ..)
    · intro i j h
      exact Rat.cast_lt.mpr (t.strictMono h)
  exact congrFun (hf.trans ht.symm) k

def slots (r : Resolution) {B : Band} {h : ℚ} {D : Finset (ℚ × ℚ)}
    (ed : B.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    (eh : (h:ℝ) = r.η) : Labels (r.Index B) :=
  (Labels.fin (Mesh.centers h D).card).change
    { toFun i := ⟨i.val, by rw [← r.node_count ed eh]; exact i.isLt⟩
      invFun i := ⟨i.val, by rw [r.node_count ed eh]; exact i.isLt⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end ExactPrice.Offset.Enumerate
namespace ExactPrice.Offset.IndexOrder
open Enumerate
variable {Q : DigitPrime ℚ} {E ι : Type} [Fintype ι] {L : Band}
    {lows : ι → Low Q E}

def low (r : LowSensors.Resolution) (P : LowPoints L lows)
    {h : ℚ} (eh : (h:ℝ) = r.η) (D : Finset (ℚ × ℚ))
    (ed : L.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ)))) :
    IndexOrder (r.sensors lows) where
  sensor := sigma ((Labels.fin P.order.n).change P.order.enum) fun i =>
    slots r (P.digits_ok D ed i) eh
  head _ := unit
  side _ := empty

end ExactPrice.Offset.IndexOrder
end
