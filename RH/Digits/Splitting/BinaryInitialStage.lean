-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Holdings.BinaryInitialHold

/-! Compare the rational table with just one residue table, which
already contains the vertical word. Each new split needs a rational
upper bound and a residue lower bound. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror
open PriceDescent.Window Filter Topology Real Certified Certified.Watch
open scoped Classical

namespace UniformDigits.BinaryInitial
open BinaryChoice (division)

variable {Ω : Type*} {G : Filter Ω} {k I E : Type} [Field k]
  {n : ℕ} [Finite I] [Finite E]

def Paid (p : Ω → Obj k Plane → ℝ) (J : Ice G (ZMod 2))
    (V W : View Plane I) (b : I → Fin n → ZMod 2)
    (budget floor err : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u in G,
    Direct.valueAt (p u) V + budget + floor ≤
      J.center (W ⊔ View.copy tip b) u + err + ε

variable {p : Ω → Obj k Plane → ℝ} {J : Ice G (ZMod 2)} {V W : View Plane I}
  {b : I → Fin n → ZMod 2} {z f e δ : ℝ}

theorem Paid.mono_err (a : Paid p J V W b z f e) {e' : ℝ} (le : e ≤ e') :
    Paid p J V W b z f e' := by
  intro ε he
  filter_upwards [a ε he] with u h
  exact h.trans (by gcongr)

theorem Paid.reindex (a : Paid p J V W b z f e) [Nonempty I] [Nonempty E]
    (rows : Direct.Table (G.map p)) (g : E ≃ I) :
    Paid p J (V.comap g) (W.comap g) (b ∘ g) z f e := by
  intro ε he
  filter_upwards [a ε he, eventually_map.mp (Direct.pull rows.toReading V g),
    J.center_comap (W ⊔ View.copy tip b) g g.surjective]
      with u res hi e₁
  rw [show W.comap g ⊔ View.copy tip (b ∘ g) =
      (W ⊔ View.copy tip b).comap g by rfl, e₁]
  exact (add_le_add (add_le_add hi le_rfl) le_rfl).trans res

theorem Paid.advance (a : Paid p J V W b z f e)
    (V' W' : View Plane E) (b' : E → Fin n → ZMod 2)
    {low high : ℝ} (cost : high - low ≤ δ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in G,
      Direct.valueAt (p u) V' - Direct.valueAt (p u) V ≤ high + ε)
    (tipLo : ∀ᶠ u in G, low ≤ J.center (W' ⊔ View.copy tip b') u -
      J.center (W ⊔ View.copy tip b) u) :
    Paid p J V' W' b' z f (e+δ) := by
  intro ε he
  filter_upwards [a _ (half_pos he),h _ (half_pos he),tipLo] with u old r t
  linarith only [old,r,t,cost]

variable [Nonempty I]

theorem Paid.step_integer (a : Paid p J V W b z f e) (rows : Direct.Table (G.map p))
    (S A B : Finset Plane) (x : I → ℤ) (M T : ℕ) [NeZero M]
    (hv : V.center.HoldsOn (Cell.hull S) x)
    (ht : ∀ i, |x i| ≤ (T:ℤ))
    (pay : (Cell.hull (S ∪ A)).width * Real.log M +
      ((Cell.hull (S ∪ B)).width - (Cell.hull S).width) * Real.log ((M:ℝ)+2*T) -
      (Cell.hull ((S ∪ A) ∪ B)).width * Real.log M ≤ δ) :
    Paid p J (V.comap Prod.fst ⊔ division S A B (fun i : I × Fin M => x i.1)
      (fun i => i.2.val))
      (W.comap Prod.fst ⊔ division S A B (fun i : I × Fin M => x i.1)
      (fun i => i.2.val)) (b ∘ Prod.fst) z f (e+δ) := by
  refine a.advance _ _ _ pay
    (fun ε he => eventually_map.mp (direct_upper rows V S A B x M T hv ht he)) ?_
  rw [sup_right_comm]
  exact integer_lower J (W ⊔ View.copy tip b) S A B x M

theorem Paid.pad (a : Paid p J V W b z f e) (rows : Direct.Table (G.map p))
    (X : Type) [Finite X] [Nonempty X] (S T : Finset Plane) :
    Paid p J (V.prod (View.copies S (id : X → X))) (W.prod (View.copies T (id : X → X)))
      (b ∘ Prod.fst) (z + ((Cell.hull T).width - (Cell.hull S).width) *
        Real.log (Nat.card X)) f e := by
  intro ε he
  let U := View.copies S (id : X → X)
  let R := View.copies T (id : X → X)
  have eq : (W.prod R ⊔ View.copy tip (b ∘ Prod.fst)) =
      (W ⊔ View.copy tip b).prod R := by
    change W.comap Prod.fst ⊔ R.comap Prod.snd ⊔ _ = _
    rw [sup_right_comm]
    rfl
  filter_upwards [a _ (half_pos he), eventually_map.mp (Direct.prod rows.toReading V U),
    eventually_map.mp (Direct.copies_width rows X S (half_pos he)), J.center_copies_width X T,
    J.center_prod (W ⊔ View.copy tip b) R]
      with u prev h0 h1 j0 j2
  change Direct.valueAt (p u) (V.prod U) = _ at h0
  change J.center R u = _ at j0
  rw [eq,h0,j2,j0]
  change |Direct.valueAt (p u) U - _| ≤ _ at h1
  linarith only [prev,(abs_le.mp h1).2]
end UniformDigits.BinaryInitial
