import Supplement.Sector.DirectScale
import RH.Primes.Bands.BinaryIntervalsCells
import RH.Digits.Parameters.BinaryComputeInput

/- Feed the original binary shifts to the layer printer. No choice of
   a real band, number field or prime enters the list of rational costs. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open UniformDigits UniformDigits.Whole UniformDigits.Whole.End UniformDigits.Whole.End.Single
open UniformDigits.BinaryCompute Primes NumberField Thermal.Witness
open Disk.Binary

namespace TicketAmounts

variable (v : Params) (n : ℕ) (e : Fin (C v.J v.t) → ℤ) (s : LayerScale)

def shiftTable := Intervals.gridTable v.J v.t e 1
def width := m v.J v.t + extra

def shiftPrint :=
  let T := shiftTable v e
  let w := width v
  let R := profile v n T s w
  (denominator s.H, A v n T s w, basePrice v n T s w,
    (listing (Axis v n T w)).map
      (fun i => (Encodable.encode i,R.tap i,R.row i,R.tapCost i,R.rowCost i)))

theorem shiftBand (he : ∀ i, -(v.t:ℤ) ≤ e i ∧ e i < v.t) :
    ∃ outer : Band, RegularL v.b v.m v.q outer outer ∧ Restart.Prints (shiftTable v e) outer := by
  have h : 2 ≤ b v.t := by
    rw [← BinaryExchange.base_eq v]
    exact v.q_two.trans v.q_le_b
  obtain ⟨a,reg,ht⟩ := Intervals.regular v.large h he
  exact ⟨a,BinaryExchange.regular v reg,ht⟩

theorem from_shift (clear : Cleared v n (shiftTable v e) s.H (width v))
    (he : ∀ i, -(v.t:ℤ) ≤ e i ∧ e i < v.t) :
    let T := shiftTable v e
    let w := width v
    let t := k v n T s w
    ∃ (outer core : Band) (reg : RegularL v.b v.m v.q outer core)
        (ht : Restart.Prints T outer),
      let p := plan v n reg
      let f := rowEquiv v n T reg ht w
      0 < t ∧ (∑ i, ((p i).e:ℝ) * (p i).limit) + (n:ℝ)*w ≤ t ∧
      (profile v n T s w).Names t (BinomialRead.Rows.row p n w s.H ∘ f)
        (BinomialRead.Rows.loc p n w s.H ∘ f) ∧
      (basePrice v n T s w).val =
        (∑ i, (p i).price) - (∑ i, (p i).gap t) + ∑ i, (BinomialRead.Rows.mask p n w s.H i).dummy t := by
  intro T w t
  obtain ⟨outer,reg,ht⟩ := shiftBand v e he
  exact ⟨outer,outer,reg,ht,positive v n T s w,large v n T reg ht s w,
    names v n T reg ht s w,base_ok v n T reg ht s w clear⟩

theorem regular (J t : ℕ) (hJ : 100000 ≤ J) (ht : OneParameters.threshold J ≤ t)
    (e : Fin (C J t) → ℤ) (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t) :
    let v := input hJ ht
    ∃ outer core : Band, RegularL v.b v.m v.q outer core ∧
      Restart.Prints (Intervals.gridTable J t e 1) outer := by
  obtain ⟨a,h,b⟩ := shiftBand (input hJ ht) e he
  exact ⟨a,a,h,b⟩

end TicketAmounts
