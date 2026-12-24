import RH.Digits.Splitting.BinaryPaidStep
import RH.Digits.Comparison.WeightTablePrice

import RH.Digits.Holdings.WeightThreeView
import RH.Digits.Tables.WeightTripleChoice

/-! The two cuts of xy use the same bound, independently of each other. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.Weight.Table
open BinaryCompute (Params)
open BinaryInitial
open BinaryChoice (tips layout at_origin)
open BinaryPaid (splitView)
open Budget (Tfinal Tfinal_pos N N_pos)

variable {Ω : Type*} {G : Filter Ω} {K I : Type} [Field K]
  {p : Ω → Obj K Plane → ℝ} {J : Ice G (ZMod 2)} {V : View Plane I}

abbrev baseFee (v : Params) : ℝ := 1 / (v.B : ℝ)^5000 / 4

variable (v : Params)

/-- Each cut uses the same length. -/
private theorem base_cut (rows : Direct.Table (G.map p))
    (S : Finset Plane) {u w : Plane} (hu : u ≠ 0) (hw : w = -u)
    {T : ℕ} (ht : 0 < T) (x : I → ℤ) (le : T ≤ 3 * Tfinal v 0 * N v 0)
    (bound : ∀ i, |x i| ≤ (T:ℤ)) (held : V.center.HoldsOn (Cell.hull S) x) :
    Extends p J V (splitView S
      (tips (outLength v 0) (OneFan.strength (layout v) 0) u)
      (tips (outLength v 0) (OneFan.strength (layout v) 0) w)
      x (2 * T * N v 0)) (baseFee v) := by
  have hm := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ht) (N_pos v 0)
  subst w
  intro L _ _ n π V₁ V₂ b z f e h₁ paid
  exact BinaryPaid.split (J:=J) (V:=V) rows S _ _ x hm held bound
    (out_pay v 0 S hu ht le) π h₁ paid

def baseView (u w : Plane) (x : I → ℤ) :
    View Plane (I × Triple.Choice (Tfinal v 0) (N v 0)) :=
  let t := tips (outLength v 0) (OneFan.strength (layout v) 0)
  thirds ∅ (t u) (t (-u)) (t w) (t (-w)) (x ∘ Prod.fst)
    (fun i => Triple.value _ _ i.2)

theorem base_out (rows : Direct.Table (G.map p))
    (u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) (x : I → ℤ)
    (bound : ∀ i, |x i| ≤ (Tfinal v 0 : ℤ)) :
    Extends p J V (baseView v u w x) (baseFee v * 2) := by
  let T := Tfinal v 0
  let L := N v 0
  have ht : 0 < T := Tfinal_pos v 0
  have hl : 0 < L := N_pos v 0
  let t := tips (outLength v 0) (OneFan.strength (layout v) 0)
  let M := 2 * T * L
  have le : T ≤ 3 * T * L :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_mul_of_pos_right _ hl)
  let _ : Nonempty (Fin M) := ⟨⟨0,Nat.mul_pos (Nat.mul_pos (by decide) ht) hl⟩⟩
  let R := splitView ∅ (t w) (t (-w)) x M
  let Q := splitView ∅ (t u) (t (-u)) x M
  have r : Extends p J V R (baseFee v) :=
    base_cut v rows ∅ hw rfl ht x le bound (at_origin _)
  have q : Extends p J V Q (baseFee v) :=
    base_cut v rows ∅ hu rfl ht x le bound (at_origin _)
  rw [mul_two]
  intro L₀ _ _ n π V₁ V₂ b z f e h₁ paid
  exact Extends.together (D:=Fin M) (E:=Fin M) r rows q π h₁ paid

end UniformDigits.Weight.Table
