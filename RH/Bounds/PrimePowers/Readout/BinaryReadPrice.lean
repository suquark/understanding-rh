import RH.Bounds.PrimePowers.Readout.WireSum
import RH.Bounds.PrimePowers.Readout.BinomialRowsInstall

/-! The difference of the two diagonal totals is the only change of
reference price. No label of a vanished tap has to be recovered. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open RampBand
open scoped Classical
namespace UniformDigits.BinomialRead
namespace Rows
variable {ι L : Type} [Fintype ι] (A : ι → Intervals) (n w H : ℕ)

theorem read_price {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod 2))
    [Finite L] [Nonempty L] {t : ℝ} {R : Type} [CommRing R]
    (ρ : R →+* (ZMod 2)) (V : View Plane L)
    (x : ι → L → ℤ) (y : Fin n → L → ℤ) (ht : 0 < t)
    (hc : (∑ i, ((A i).e:ℝ) * (A i).limit) + (n:ℝ)*w ≤ t) :
    let T := (V.maskBose (mask A n w H)
      (letters R (signal A n w x y ∘ Sigma.fst) (number A n w ∘ Sigma.fst))).map ρ
    showRows G (fun (_:Unit) => J.center (V ⊔ bits A n w x y)) +
      value G (∑ i, (mask A n w H i).dummy t) ≤
        J.toFamily.graded (T.graded t) + value G ((∑ p, (A p).gap t) + 1) := by
  let z (b : Bit A n w) := column (signal A n w x y b) (number A n w b)
  have low := reserve_le A n w H J V z ht
  rw [Columns.grade_id] at low
  dsimp only
  rw [mask_map]
  let c := ∑ p, (A p).gap t
  have credit : ∑ i, (mask A n w H i).dummy t = (∑ i, (reserve A n w H i).dummy t) + c :=
    (sub_eq_iff_eq_add'.mp (total_diff A n w H ht))
  rw [credit,value_add,←add_assoc]
  refine (add_le_add_left low _).trans ?_
  rw [add_assoc,←value_add,add_comm _ c]
  exact add_le_add_right (value_le (add_le_add le_rfl ((div_le_one ht).mpr hc))) _

end Rows
end UniformDigits.BinomialRead
end
