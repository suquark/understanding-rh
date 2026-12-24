module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.FiniteCuts.Elimination.Interval
public import RH.Bounds.PrimePowers.Transfer.Wall

/-! A cut used repeatedly at one fixed positive margin.
The sides are selected independently on different inputs. They obey linear
relations at every tag, by subtraction on the two strict half-planes. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
open Transfer
variable {R L X : Type} [CommRing R] {T : Bose R L X} {x y : Signal R L X}
    {p a b : ℕ} {A : Set Plane}

def left (d : Cut) := {z : Plane | ⟪d.u,z⟫ < d.b}
def right (d : Cut) := {z : Plane | d.b < ⟪d.u,z⟫}

/-- Only a sum and the two complementary local bounds will be needed. -/
structure Halves (T : Bose R L X) (p : ℕ) (G : ℝ) (d : Cut)
    (x u v : Signal R L X) : Prop where
  sum : u+v=x
  lo : On T p 0 G (left d)ᶜ u
  hi : On T p 0 G (right d)ᶜ v

variable {G : ℝ} {d : Cut} {u v u' v' : Signal R L X}

theorem On.lower (h : On T p b G A x) (pos : 0 < a) (ha : a ≤ b) : On T p a G A x := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf.lower pos ha,h⟩

theorem Halves.pass (h : Halves T p G d x u v)
    (good : On T p a G A x) : On T p a G A u ∧ On T p a G A v := by
  have du : Disjoint (left d) (right d) := disjoint_left.mpr fun z h k => (show ⟪d.u,z⟫ < d.b from h).not_ge (show d.b < ⟪d.u,z⟫ from k).le
  have l := h.lo.ordinary a
  have r := h.hi.ordinary a
  constructor
  · have z := (good.mono (inter_subset_left (t := (right d)ᶜ))).add
      (r.neg.mono inter_subset_right)
    rw [← h.sum,add_neg_cancel_right] at z
    apply (z.union l).mono
    intro t ht
    by_cases hl : t ∈ left d
    · exact Or.inl ⟨ht,disjoint_left.mp du hl⟩
    · exact Or.inr hl
  · have z := (good.mono (inter_subset_left (t := (left d)ᶜ))).add
      (l.neg.mono inter_subset_right)
    rw [← h.sum,add_comm u v,add_neg_cancel_right] at z
    apply (z.union r).mono
    intro t ht
    by_cases hr : t ∈ right d
    · exact Or.inl ⟨ht,disjoint_left.mp du.symm hr⟩
    · exact Or.inr hr

theorem Halves.rename {Y : Type} {U : Bose R L Y} {i : X → Y}
    (h : Halves T p G d x u v) (hi : T.Embeds U i) :
    Halves U p G d (Signal.rename i x) (Signal.rename i u) (Signal.rename i v) :=
  ⟨by rw [← map_add,h.sum],h.lo.rename hi,h.hi.rename hi⟩

/-- Install just one wall. The sum is an exact polynomial identity. -/
theorem bisect (tx : T.Taps x 0) (p : ℕ) (d : Cut) (hg : 0 < G)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ (Y : Type) (V : Bose R L Y) (j : X → Y) (u v : Signal R L Y),
      T.Path V j ε ∧ V.Taps u 0 ∧ V.Taps v 0 ∧
      Halves V p G d (Signal.rename j x) u v := by
  obtain ⟨n,hn,neg,cost⟩ := d.priced hg hp
  let M := d.mask hg hn
  let V := T.mask M x
  have hr : T.Read x 0 := Pair.pl_zero ▸ Read.tap tx
  have path : T.Path V Sum.inl ε := by
    refine .mask M hr neg ?_
    simpa using! cost
  let z : Signal R L (X ⊕ M.Y) := Signal.rename Sum.inl x
  let v : Signal R L (X ⊕ M.Y) := Signal.var (Sum.inr ())
  have h := T.applied_mask M x
  have hv : V.Taps v 0 := h.side () ()
  have hu : V.Taps (z-v) (M.head ()) := by
    have u := h.head ()
    rw [Mask.share_none] at u
    have sum : ∑ y : M.Y, (Signal.var (R:=R) (L:=L) (Sum.inr (α:=X) y)) = v := by
      change (∑ y : Unit, (Signal.var (R:=R) (L:=L) (Sum.inr (α:=X) y))) = _
      rw [Fintype.sum_unique]
      rfl
    rw [sum] at u
    exact u
  refine ⟨_,V,_,z-v,v,path,(path.embeds.taps tx).sub hv,hv,sub_add_cancel ..,
    ⟨_,.read (.tap hu),?_⟩,⟨_,.read (.tap (h.sideFacet () none)),?_⟩⟩
  · intro a ha
    have hle : d.b ≤ ⟪d.u,a⟫ := not_lt.mp ha
    change G ≤ (Pair.mk (n • d.u) (G-n*d.b)) a
    rw [Pair.mk_apply,real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left hle hn.le]
  · intro a ha
    have hle : ⟪d.u,a⟫ ≤ d.b := not_lt.mp ha
    change G ≤ (Pair.mk (-(n • d.u)) (G+n*d.b)) a
    rw [Pair.mk_apply,inner_neg_left,real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left hle hn.le]

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
