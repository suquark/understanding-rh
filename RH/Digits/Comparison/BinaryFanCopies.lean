import RH.Digits.Comparison.BinaryInitialFan

/-! Monotonicity with the vertical word present gives a zero lower
bound. The rational cost is the increase of width at the old cell. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.BinaryInitial
variable {Ω : Type*} {G : Filter Ω} {k I X : Type} [Field k]
    [Finite I] [Nonempty I] [Finite X] {n : ℕ}
    {p : Ω → Obj k Plane → ℝ} {J : Ice G (ZMod 2)} {V : View Plane I}
    {b : I → Fin n → ZMod 2} {z f e : ℝ}

/-- Each step uses its own width increment. The existing copies in the
larger joint view still supply the next original cell. -/
theorem Paid.copy_sum (a : Paid p J V V b z f e)
    (rows : Direct.Table (G.map p)) {T : Type} [Fintype T]
    (site : Plane) (x : T → I → X) (U : T → Cell)
    (held : ∀ i, V.center.HoldsOn (U i) (x i)) :
    let W := V ⊔ View.join (fun i => View.copy site (x i))
    Paid p J W W b z f (e + (∑ i, ((U i ⊔ Cell.seg site).width - (U i).width)) *
      Real.log (Nat.card X)) := by
  let fee (i : T) := (U i ⊔ Cell.seg site).width - (U i).width
  let L := Real.log (Nat.card X)
  let B := fun i => View.copy site (x i)
  have apply_one {W : View Plane I} {d : ℝ} (i : T)
      (old : V ≤ W) (pay : Paid p J W W b z f d) :
      Paid p J (W ⊔ B i) (W ⊔ B i) b z f (d+fee i*L) := by
    have know := (held i).mono (View.center_mono old)
    have cost {ε : ℝ} (pos : 0 < ε) :
        ∀ᶠ u in G.map p, Direct.valueAt u (W ⊔ B i) - Direct.valueAt u W ≤ fee i*L + ε := by
      filter_upwards [Direct.reveal_cell rows W (x i) (U i) {site} know pos] with t h
      rw [View.copies_singleton,Cell.hull_singleton] at h
      exact sub_le_iff_le_add'.mpr (by rw [←add_assoc]; exact h)
    have le : W ≤ W ⊔ B i := le_sup_left
    refine pay.advance _ _ _ (low:=0) (high:=fee i*L) (by simp)
      (fun _ he => eventually_map.mp (cost he)) ?_
    exact (J.center_mono (sup_le_sup le le_rfl)).mono fun _ h => sub_nonneg.mpr h
  suffices all : ∀ t : Finset T, Paid p J (V ⊔ t.sup B) (V ⊔ t.sup B) b z f (e + (∑ i ∈ t, fee i)*L) by
    simpa only [View.join_eq_sup] using all Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using a
  | @insert i t hi ih =>
    rw [Finset.sup_insert,sup_comm (B i),← sup_assoc,Finset.sum_insert hi,
      add_comm (fee i),add_mul,← add_assoc]
    exact apply_one i le_sup_left ih

end UniformDigits.BinaryInitial
