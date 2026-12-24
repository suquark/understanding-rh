module
public import RH.Prices.WireGrid.Direct.DirectTariff
public import RH.Prices.WireGrid.Direct.DirectPacking
public import RH.Prices.WireGrid.Second.EndUniform

/-! The same integer powers already stored in the grid certificate
supply the bundles used by the product comparison. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open scoped Classical Pointwise
namespace FiniteStock.Shifts.Second.Cable
open Direct
variable {K ι I S : Type} [Field K] [Fintype ι] [Fintype I] [NumberField K]
  [TensorHeight.Rows K] {n d : ℕ} {t : Ticket K ι I n} {A : Arms ι I}
  {f : Base ι I → S} {V : Menu K S} {q : ℚ}

lemma packs (supply : Supply t.fixed A f V (d*q)) (links : ∀ x y, t.r < t.table.wire x y)
    (hd : 0 < d) (hq : 0 < q) :
    Packs (tariff t.fixed A f) (V : Set (Obj K S)) ((d:ℝ)*q) := by
  have pos : 0 < (d:ℚ)*q := mul_pos (Nat.cast_pos.mpr hd) hq
  refine ⟨mul_pos (Nat.cast_pos.mpr hd) (Rat.cast_pos.mpr hq),V.live,?_⟩
  intro j
  let a := amount t.fixed A j
  have paid : 0 < a := amount_pos A links j
  refine ⟨⌈d*q/a⌉₊,Nat.ceil_pos.mpr (div_pos pos paid),supply j,?_⟩
  change (d:ℝ)*(q:ℝ) ≤ (⌈d*q/a⌉₊:ℝ)*(a:ℝ)
  exact_mod_cast (div_le_iff₀ paid).mp (Nat.le_ceil (d*q/a))

end FiniteStock.Shifts.Second.Cable
end
