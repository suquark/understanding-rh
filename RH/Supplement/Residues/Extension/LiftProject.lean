module
public import RH.Supplement.Residues.Extension.LiftPinned

/-! For an eventual system in one fixed residue family, compute a
prefix that permits *every* passing ground answer to be extended. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

variable {p : ℕ} [Fact p.Prime]
variable (t : Request p)

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod p} {Ω : Type*} {G : Filter Ω}
    (w : ℚ ≃+* K) (D : Paired Z j ρ G)

def Admitted : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ z in G,
    t.holds δ (Sum.elim (Claim.old w (D.old z)) (D.sheet.val z ∘ Lift.name))

theorem admits_tol (a : Amount) (ha : 0 < a.val) (h : Admitted t w D) :
    ∀ᶠ n : ℕ in atTop, exclude (reject t a) (prefixAt n) = true := by
  apply detected w (Z:=Z)
  rw [← D.recover,eventually_map]
  filter_upwards [h _ (half_pos ha)] with z hz
  rw [holdsAt,Test.rename_ok]
  refine Elimination.live id Lift.column (loosen a t)
    (w:=Claim.old w (D.old z)) (y:=D.sheet.val z ∘ Lift.display) (neg_lt_zero.mpr (half_pos ha)) ?_
  rw [loosen_ok]
  have e : -a.val / 2 + a.val = a.val / 2 := by ring
  rw [neg_div] at e
  rw [e]
  exact hz

end ExactPrice.Residue.Room
end
