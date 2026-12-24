module
public import RH.Bounds.Assembly.DemandPocket
import Mathlib.Tactic.Linarith

/-! Keep the copy count, row degrees and power degrees fixed when
lifting a nonzero sector of an integral Bose system to ordinary prices. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness PriceDescent Window Panel
open scoped Classical

namespace UniformDigits.BinomialRead
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}
    {L X : Type} [Finite L] [Finite X]

theorem expand_bose {k : Type} [Field k] (φ : 𝓞 ℚ →+* k)
    (T : Bose (𝓞 ℚ) L X) (t : ℝ) (n : ℕ) (d : Graded.Deg X T.I) :
    (((T.map φ).graded t).sectorView n d).expand (((T.map φ).graded t).sector n d) =
      φ ∘ ((T.graded t).sectorView n d).expand ((T.graded t).sector n d) := by
  have e : ((T.map φ).graded t).sector n d = φ ∘ (T.graded t).sector n d := by
    apply funext
    refine Graded.sector_map _ _ φ ?_
    intro l a
    exact T.graded_map_coeff t φ l a
  rw [e]
  exact ((T.graded t).sectorView n d).expand_hom φ _

/-- The ordinary lift exists before the tolerance and the paired reading
are chosen. In particular a finite list of reductions has a fixed list
of ordinary lifts. -/
theorem same_sector (D : Paired Z j ρ G) (T : Bose (𝓞 ℚ) L X) (t : ℝ)
    (a : ((T.map ρ).graded t).LiveTest) :
    ∃ r : ((T.map j).graded t).LiveTest, r.val = a.val ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ u in G, D.sheet.toFamily.grade ((T.map ρ).graded t) a u ≤
        ((T.map j).graded t).evaluation r (D.old u).H + ε := by
  let n := a.val.1
  let d : Graded.Deg X T.I := a.val.2
  let Y := (T.graded t).sectorView n d
  let U := Y.expand ((T.graded t).sector n d)
  have ha := ((((T.map ρ).graded t).sectorView_separates n d).expand_eq_zero _).not.mpr a.prop.2
  have nz : ρ ∘ U ≠ 0 := (expand_bose ρ T t n d) ▸ ha
  have lift : j ∘ U ≠ 0 := Visit.faithful j (Visit.valid ρ nz)
  have nb : ((T.map j).graded t).sector n d ≠ 0 := by
    rw [← expand_bose j T t n d] at lift
    exact ((((T.map j).graded t).sectorView_separates n d).expand_eq_zero _).not.mp lift
  let r : ((T.map j).graded t).LiveTest := ⟨⟨n,d⟩,a.prop.1,nb⟩
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr a.prop.1
  refine ⟨r,rfl,fun ε he => ?_⟩
  filter_upwards [D.under Y.layout U nz (mul_pos he pos)] with u hu
  let A := (T.map ρ).graded t
  let B := (T.map j).graded t
  change (D.sheet.toFamily.real (A.sectorView n d).layout
      ((A.sectorView n d).expand (A.sector n d)) u + (T.graded t).score d) / n ≤
    ((D.old u).H (ticket (B.sectorView n d).layout
      ((B.sectorView n d).expand (B.sector n d))) + (T.graded t).score d) / n + ε
  unfold A B
  rw [expand_bose,expand_bose]
  change (D.sheet.toFamily.real Y.layout (ρ ∘ U) u + (T.graded t).score d) / n ≤
    ((D.old u).H (ticket Y.layout (j ∘ U)) + (T.graded t).score d) / n + ε
  rw [D.sheet.toFamily.on_live _ _ nz,div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  linarith only [hu]

end UniformDigits.BinomialRead
end
