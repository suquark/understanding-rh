import RH.Digits.Splitting.BinaryPaidJoin

/-! The first choices of a new row may depend on the previous rows.
Append the full dependent product for this row, then reassociate it with
the previous choices. The underlying assignment still contains both. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits
namespace BinaryInitial

variable {Ω : Type*} {G : Filter Ω} {k I D E : Type} [Field k]
  {p : Ω → Obj k Plane → ℝ} {J : Ice G (ZMod 2)} {V : View Plane I}
  [Finite D] {R : View Plane (I × D)} {x : ℝ}

theorem Extends.pull (h : Extends p J V R x) {F : Type} (π : F → I)
    {U : View Plane F} (hv : V.comap π ≤ U) :
    Extends p J U (R.comap (fun i : F × D => (π i.1,i.2))) x := by
  intro L _ _ n ρ V' W' b z f e hv' paid
  exact h (π ∘ ρ) (V':=V') (W':=W') (fun _ _ _ r => hv (hv' r)) paid

def chain (R : View Plane (I × D)) (Q : View Plane ((I × D) × E)) : View Plane (I × D × E) :=
  R.comap (fun i => (i.1,i.2.1)) ⊔ Q.comap (fun i => ((i.1,i.2.1),i.2.2))

theorem Extends.follow [Nonempty D] [Finite E] [Nonempty E]
    {Q : View Plane ((I × D) × E)} {y : ℝ}
    (h : Extends p J V R x) (rows : Direct.Table (G.map p))
    (h' : Extends p J (V.comap Prod.fst ⊔ R) Q y) :
    Extends p J V (BinaryInitial.chain R Q) (x+y) := by
  intro L _ _ n π V' W' b z f e hv paid
  have first := h π hv paid
  let g (i : L × D) := (π i.1,i.2)
  have second := h' g (V' := V'.comap Prod.fst ⊔ R.comap g)
    (W' := W'.comap Prod.fst ⊔ R.comap g) (fun _ _ _ t => ⟨hv t.1,t.2⟩) first
  have result := second.reindex rows (Equiv.prodAssoc L D E).symm
  have eq (U : View Plane L) :
      ((U.comap Prod.fst ⊔ R.comap g).comap Prod.fst ⊔
        Q.comap (fun i : (L × D) × E => (g i.1,i.2))).comap (Equiv.prodAssoc L D E).symm =
      U.comap Prod.fst ⊔ (BinaryInitial.chain R Q).comap (fun i => (π i.1,i.2)) :=
    View.ext fun _ _ _ => and_assoc
  rw [eq,eq,add_assoc] at result
  exact result

theorem Extends.chain [Nonempty D] [Finite E] [Nonempty E]
    {Q : View Plane ((I × D) × E)} {y : ℝ}
    (h : Extends p J V R x) (rows : Direct.Table (G.map p))
    (h' : Extends p J R Q y) : Extends p J V (BinaryInitial.chain R Q) (x+y) :=
  h.follow rows (h'.pull id le_sup_right)

theorem Extends.together [Nonempty D] [Finite E] [Nonempty E] {Q : View Plane (I × E)} {y : ℝ}
    (h : Extends p J V R x) (rows : Direct.Table (G.map p))
    (h' : Extends p J V Q y) :
    Extends p J V (R.comap (fun i : I × D × E => (i.1,i.2.1)) ⊔
      Q.comap (fun i => (i.1,i.2.2))) (x+y) :=
  h.follow rows (h'.pull Prod.fst le_sup_left)

end BinaryInitial

namespace BinaryPaid
open BinaryChoice BinaryInitial

variable {Ω : Type*} {G : Filter Ω} {k I : Type} [Field k]
  {p : Ω → Obj k Plane → ℝ} {J : Ice G (ZMod 2)} {V : View Plane I}

def splitView (S A B : Finset Plane) (x : I → ℤ) (M : ℕ) : View Plane (I × Fin M) :=
  division S A B (x ∘ Prod.fst) (fun i => i.2.val)

theorem split (rows : Direct.Table (G.map p))
    (S A B : Finset Plane) (x : I → ℤ) {M T : ℕ} (hm : 0 < M)
    (hv : V.center.HoldsOn (Cell.hull S) x)
    (ht : ∀ i, |x i| ≤ (T:ℤ)) {δ : ℝ}
    (cost : (Cell.hull (S ∪ A)).width * Real.log M +
      ((Cell.hull (S ∪ B)).width - (Cell.hull S).width) * Real.log ((M:ℝ)+2*T) ≤
      (Cell.hull ((S ∪ A) ∪ B)).width * Real.log M + δ) :
    Extends p J V (splitView S A B x M) δ := by
  intro L _ _ n π V' W' b z f e hv' paid
  let _ : NeZero M := ⟨hm.ne'⟩
  exact paid.step_integer rows S A B (x ∘ π) M T
    (hv.pull_center (hv'.trans V'.le_center))
    (fun i => ht (π i)) (sub_le_iff_le_add'.mpr cost)

end BinaryPaid
end UniformDigits
