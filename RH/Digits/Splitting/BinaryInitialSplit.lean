-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Holdings.BinaryChoiceLocal
import RH.Bounds.Cold.ShareMove
import Mathlib.Order.Filter.Basic
import RH.Geometry.Reflection.Pages.Spec
import RH.Bounds.Demand.DemandSeats
import RH.Digits.Arithmetic.Width
import RH.Geometry.Width.Generate

/-! Each integer or binary split has a common lower bound for every
residue price, including after extra copies. The upper bound also
works with the finite rational table and an arbitrary tolerance. -/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open PriceDescent.Window Filter Topology Real Certified Certified.Watch
open scoped Classical

namespace UniformDigits.BinaryInitial
open BinaryChoice (division)

variable {Ω : Type*} {G : Filter Ω} {I X k : Type} [Field k]

def bitDivision {I X : Type} [AddCommGroup X] (S A B : Finset Plane)
    (x y : I → X) : View Plane I :=
  View.copies (S ∪ A) y ⊔ View.copies B (fun i => x i - y i)

variable [Finite I] [Nonempty I]

/-- A complete pair of residues occurs for each extension of an
assignment. The field k used in the comparison need not equal X. -/
theorem bit_lower [AddCommGroup X] [Finite X] (J : Ice G k)
    (V : View Plane I) (S A B : Finset Plane) (x : I → X) :
    ∀ᶠ u in G, (Cell.hull ((S ∪ A) ∪ B)).width * Real.log (Nat.card X) ≤
      J.center (V.comap Prod.fst ⊔ bitDivision S A B (fun z : I × X => x z.1) Prod.snd) u
        - J.center V u := by
  let W := V.comap Prod.fst ⊔ bitDivision S A B (fun z : I × X => x z.1) Prod.snd
  have e : ShareTransfer.images V.center x (· - ·) B (S ∪ A) = W.center := by
    ext p i j
    constructor
    · rintro ⟨⟨h,r⟩,s,l,t⟩
      exact ⟨⟨h,t,l⟩,fun hp => Prod.ext (r hp) (s hp)⟩
    · rintro ⟨⟨h,t,l⟩,r⟩
      exact ⟨⟨h,fun hp => congrArg Prod.fst (r hp)⟩,fun hp => congrArg Prod.snd (r hp),l,t⟩
  have lo := ShareTransfer.injection_lower J V.center x (· - ·) B (S ∪ A)
    V.separates_center (one_ne_zero : (1 : I → k) ≠ 0)
    (fun _ _ _ h => sub_right_injective h) (V.has_center_zero _)
  rw [e,Finset.union_comm B,show tmul (1 : I → k) (1 : X → k) = 1 by ext; simp] at lo
  exact lo.mono fun _ h => le_sub_iff_add_le'.mpr h

theorem integer_lower (J : Ice G k) (V : View Plane I) (S A B : Finset Plane)
    (x : I → ℤ) (M : ℕ) [NeZero M] :
    ∀ᶠ u in G, (Cell.hull ((S ∪ A) ∪ B)).width * Real.log M ≤
      J.center (V.comap Prod.fst ⊔ division S A B (fun z : I × Fin M => x z.1)
        (fun z => z.2.val)) u - J.center V u := by
  let W := V.comap Prod.fst ⊔ division S A B (fun z : I × Fin M => x z.1) (fun z => z.2.val)
  let lift (z : I × ZMod M) : I × Fin M := (z.1, ⟨z.2.val,z.2.val_lt⟩)
  let f (i : I) : ZMod M := x i
  have hi : V.comap Prod.fst ⊔ bitDivision S A B (fun z : I × ZMod M => f z.1)
      Prod.snd ≤ W.comap lift := by
    intro p i j h
    refine ⟨h.1, fun hp => ?_, fun hp => ?_⟩
    · exact ZMod.val_injective _ (h.2.1 hp)
    · have e := congrArg (fun t : ℤ => (t : ZMod M)) (h.2.2 hp)
      change f i.1 - i.2 = f j.1 - j.2
      simpa only [lift,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val] using e
  filter_upwards [bit_lower J V S A B f, J.center_mono hi,
    J.center_comap_le W lift] with u b c d
  rw [Nat.card_zmod] at b
  exact b.trans (sub_le_sub (c.trans d) le_rfl)

variable {F : Filter (Obj k Plane → ℝ)}

/-- The new independent coordinate is paid at all old sites and A.
The dependent label can be computed at the old sites and sent to B. -/
theorem direct_pair [Finite X] [Nonempty X] {Y : Type} [Finite Y]
    (rows : Direct.Table F) (V : View Plane I) (S A B : Finset Plane)
    (y : I × X → Y)
    (hy : (V.prod (View.copies (S ∪ A) (id : X → X))).center.HoldsOn (Cell.hull S) y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in F, Direct.valueAt u
      (V.comap Prod.fst ⊔ (View.copies (S ∪ A) (Prod.snd : I × X → X) ⊔
      View.copies B y)) - Direct.valueAt u V ≤
      (Cell.hull (S ∪ A)).width * Real.log (Nat.card X) +
      ((Cell.hull (S ∪ B)).width - (Cell.hull S).width) * Real.log (Nat.card Y) + ε := by
  let W := V.prod (View.copies (S ∪ A) (id : X → X))
  filter_upwards [Direct.prod rows.toReading V (View.copies (S ∪ A) (id : X → X)),
    Direct.copies_width rows X (S ∪ A) (half_pos hε),
    Direct.reveal_cell rows W y (Cell.hull S) B hy (half_pos hε)] with u prod a b
  change Direct.valueAt u W = _ at prod
  rw [← sup_assoc, Cell.hull_union S B]
  change Direct.valueAt u (W ⊔ View.copies B y) - _ ≤ _
  linarith only [prod,(abs_le.mp a).2,b]

omit [Finite I] [Nonempty I] in
theorem pair_held [Finite X] [Nonempty X] (V : View Plane I) (S A : Finset Plane)
    {Y : Type} {x : I → Y} (hx : V.center.HoldsOn (Cell.hull S) x) :
    (V.prod (View.copies (S ∪ A) (id : X → X))).center.HoldsOn
      (Cell.hull S) (fun z => (x z.1, z.2)) := by
  let W := V.prod (View.copies (S ∪ A) (id : X → X))
  have hy : W.center.HoldsOn (Cell.hull (S ∪ A)) Prod.snd :=
    View.holdsOn_hull_iff.mpr (fun _ h => View.Holds.actual fun _ _ hz => hz.1.2 h)
  have hx' : W.center.HoldsOn (Cell.hull S) (fun z => x z.1) :=
    hx.pull_center (le_sup_left.trans W.le_center)
  exact hx'.pair (hy.subset (by rw [Cell.hull_union]; exact (le_sup_left : Cell.hull S ≤ Cell.hull S ⊔ Cell.hull A)))

theorem direct_bit [AddCommGroup X] [Finite X]
    (rows : Direct.Table F) (V : View Plane I) (S A B : Finset Plane) (x : I → X)
    (hx : V.center.HoldsOn (Cell.hull S) x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in F, Direct.valueAt u
      (V.comap Prod.fst ⊔ bitDivision S A B (fun z : I × X => x z.1) Prod.snd)
      - Direct.valueAt u V ≤
      (Cell.hull (S ∪ A)).width * Real.log (Nat.card X) +
      ((Cell.hull (S ∪ B)).width - (Cell.hull S).width) * Real.log (Nat.card X) + ε := by
  exact direct_pair rows V S A B _ ((pair_held (X:=X) V S A hx).map (fun z => z.1-z.2)) hε

theorem direct_upper (rows : Direct.Table F) (V : View Plane I) (S A B : Finset Plane)
    (x : I → ℤ) (M T : ℕ) [NeZero M]
    (hx : V.center.HoldsOn (Cell.hull S) x) (ht : ∀ i, |x i| ≤ (T : ℤ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in F, Direct.valueAt u (V.comap Prod.fst ⊔
      division S A B (fun z : I × Fin M => x z.1) (fun z => z.2.val)) - Direct.valueAt u V ≤
      (Cell.hull (S ∪ A)).width * Real.log M +
      ((Cell.hull (S ∪ B)).width - (Cell.hull S).width) * Real.log ((M:ℝ)+2*T) + ε := by
  let W := V.prod (View.copies (S ∪ A) (id : Fin M → Fin M))
  let y (z : I × Fin M) : Fin (M + 2*T) := ⟨(x z.1 - z.2.val + T + M - 1).toNat, by
    obtain ⟨l,r⟩ := abs_le.mp (ht z.1)
    have := z.2.isLt
    omega⟩
  have hy : W.center.HoldsOn (Cell.hull S) y := by
    refine (pair_held (X:=Fin M) V S A hx).of_fiber ?_
    intro i j e
    apply Fin.ext
    simp only [y, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  have h : V.comap Prod.fst ⊔ division S A B (fun z : I × Fin M => x z.1) (fun z => z.2.val)
      ≤ W ⊔ View.copies B y := by
    rintro p i j ⟨e,w⟩
    refine ⟨e.1,fun hp => congrArg Fin.val (e.2 hp),fun hp => ?_⟩
    have same := congrArg Fin.val (w hp)
    obtain ⟨l,r⟩ := abs_le.mp (ht i.1)
    obtain ⟨l',r'⟩ := abs_le.mp (ht j.1)
    have a := i.2.isLt
    have b := j.2.isLt
    change x i.1 - (i.2.val:ℤ) = x j.1 - (j.2.val:ℤ)
    simp only [y] at same
    omega
  filter_upwards [direct_pair rows V S A B y hy hε, Direct.mono rows.toReading h] with u c d
  rw [←sup_assoc, Nat.card_fin, Nat.card_fin] at c
  push_cast at c
  exact (sub_le_sub d le_rfl).trans c

end UniformDigits.BinaryInitial
