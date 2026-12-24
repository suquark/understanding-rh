module
public import RH.Prices.WireGrid.Second.EndUniform
public import RH.Prices.WireGrid.Average.WireRound

/-! Divide both the unit budget and every quote by s when reading
the old plane. Their ratios and hence the required powers are unchanged. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open scoped Classical
namespace FiniteStock.Shifts.Second
open WireTicket WireGrid

variable {K ι I S : Type} [Field K] [NumberField K] [TensorHeight.Rows K]
  [Fintype ι] [Fintype I] [Nonempty I] {n : ℕ}

theorem power_table (t : Ticket K ι I n) (A : Arms ι I) (k : Base ι I → S)
    {q : ℚ} {s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (links : ∀ x y, t.r < t.table.wire x y) :
    ∃ d : ℕ, 0 < d ∧ ∃ V : Menu K S, Supply t.fixed A k V (d*q) ∧
      ∀ B : Rows K S, ∀ᶠ p in B.rows, Limits t A k p (s:ℝ)⁻¹ →
        pay p V ≤ (d:ℝ)*((q:ℝ)/s) := by
  have pos : 0 < (s:ℚ) := Nat.cast_pos.mpr hs
  let x := Classical.arbitrary I
  have live : ∃ j : Item t.fixed, factor t.fixed k j ≠ 0 :=
    ⟨.inr (.inr (.inl (x,x))),Raw.edge_ne _ _ _ _⟩
  obtain ⟨d,hd,V,items,price⟩ := WireUpper.exact_powers (div_pos hq pos)
    (factor t.fixed k) (fun j => amount t.fixed A j / (s:ℚ)) live
    (fun j => div_pos (amount_pos A links j) pos)
  refine ⟨d,hd,V,?_,fun B => ?_⟩
  · intro j
    have eq : (d:ℚ)*(q/s)/(amount t.fixed A j / s) = d*q/amount t.fixed A j := by
      rw [←mul_div_assoc,div_div_div_cancel_right₀ pos.ne']
    rw [←eq]
    exact items j
  filter_upwards [price B] with p payV limits
  have cap (j : Item t.fixed) : p (factor t.fixed k j) ≤ ((amount t.fixed A j / s:ℚ):ℝ) := by
    rw [Rat.cast_div,Rat.cast_natCast,div_eq_inv_mul]
    exact limits_iff.mp limits j
  simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_div] using payV cap

end FiniteStock.Shifts.Second
end
