module
public import RH.Prices.WireGrid.Second.EndSupply
public import RH.Prices.WireGrid.Second.EndLimits
public import RH.Prices.Transit.PayRows
import Mathlib.Tactic.Positivity

/-! Read one finite power list at any scale and after any change of names. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open scoped Classical
namespace FiniteStock.Shifts.Second
open WireTicket WireGrid

variable {K ι I S T : Type} [Field K] [NumberField K] [TensorHeight.Rows K]
  [Fintype ι] {n : ℕ} {t : Ticket K ι I n} {A : Arms ι I}
  {k : Base ι I → S} {V : Menu K S} {ρ : ℚ}

lemma map_factor (t : Ticket K ι I n) (k : Base ι I → S) (g : S → T) (j : Item t.fixed) :
    Obj.map g (factor t.fixed k j) = factor t.fixed (g ∘ k) j := by
  rcases j with b | b | xy | xv
  · simp only [factor,Sum.elim_inl,Obj.map_map]; rfl
  · simp only [factor,Sum.elim_inr,Sum.elim_inl,Obj.map_map]; rfl
  · simp only [factor,Sum.elim_inr,Sum.elim_inl,← Raw.map_obj,Raw.map_edge]; rfl
  · simp only [factor,Sum.elim_inr,← Raw.map_obj,Raw.map_edge]; rfl

lemma Supply.relocate (h : Supply t.fixed A k V ρ) (g : S → T) :
    Supply t.fixed A (g ∘ k) (Menu.map g V) ρ := by
  intro j
  exact Menu.mem_map.mpr ⟨_,h j,by rw [map_pow,map_factor]⟩

lemma amount_pos (A : Arms ι I) (links : ∀ x y, t.r < t.table.wire x y) (j : Item t.fixed) :
    0 < amount t.fixed A j := by
  rcases j with b | b | xy | xv
  · exact add_pos_of_nonneg_of_pos (t.nonnegative _ b.1.property) one_pos
  · exact mul_pos (Nat.cast_pos.mpr t.scale)
      (add_pos_of_nonneg_of_pos (t.nonnegative _ b.1.property) (half_pos t.slack))
  · exact sub_pos.mpr (links _ _)
  · exact A.pos _ _

lemma limits_iff {p : Obj K S → ℝ} {α : ℝ} :
    Limits t A k p α ↔ ∀ j : Item t.fixed, p (factor t.fixed k j) ≤ α * (amount t.fixed A j:ℝ) := by
  constructor
  · intro h j
    rcases j with b | b | xy | xv
    · simpa only [factor,amount,Sum.elim_inl,Rat.cast_add,Rat.cast_one]
        using h.1.1 _ (realFees_mem.mpr b.1.property) b.2.1 b.2.2
    · simpa only [factor,amount,Sum.elim_inr,Sum.elim_inl,Rat.cast_mul,Rat.cast_add,
        Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat]
        using h.1.2.1 _ b.1.property b.2.1 b.2.2
    · simpa only [factor,amount,Sum.elim_inr,Sum.elim_inl,Rat.cast_sub,distTable]
        using h.1.2.2 xy.1 xy.2
    · exact h.2 _ _
  intro pay
  refine ⟨⟨?_,?_,?_⟩,fun x v => pay (.inr (.inr (.inr (x,v))))⟩
  · intro q hq j i
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    simpa only [factor,amount,Sum.elim_inl,Rat.cast_add,Rat.cast_one]
      using pay (.inl (⟨y,hy⟩,j,i))
  · intro q hq j i
    simpa only [factor,amount,Sum.elim_inr,Sum.elim_inl,Rat.cast_mul,Rat.cast_add,
      Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat]
      using pay (.inr (.inl (⟨q,hq⟩,j,i)))
  · intro x y
    simpa only [factor,amount,Sum.elim_inr,Sum.elim_inl,Rat.cast_sub,distTable]
      using pay (.inr (.inr (.inl (x,y))))

end FiniteStock.Shifts.Second
end
