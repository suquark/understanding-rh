module
public import RH.Bounds.Lower.DemandShift
import RH.Digits.Labels.Representation
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

open Read Profile
variable (A : Type) [AddCommGroup A] [Finite A]
variable {ι κ : Type} [Finite ι] [Finite κ]

variable [Nonempty ι]
private def cons (x : Finset Plane) (t : ι → Finset Plane) :
    Unit ⊕ ι → Finset Plane := Sum.elim (fun _ => x) t

private lemma mask_cons (x : Finset Plane) (t : ι → Finset Plane) :
    mask (cons x t) = span x ⊓ mask t := by
  rw [cons,mask_sumElim,mask_const]

/-- At the head sites the tail tuple determines its sum.
Thus no monotonicity assumption on the longer list is needed here. -/
private lemma fresh_head (x : Finset Plane) (t : ι → Finset Plane)
    (h : ∀ i, span x ≤ span (t i)) :
    ∀ᶠ u in G, J.freshCost A (cons x t) u = value A (span x) := by
  let a := fun _ : Unit => x
  have z := J.maskCost_eq_zero (((⊥ : View Plane A).shared_read id t).group
    (s:=a) (fun i => ⟨(),h i⟩))
  filter_upwards [z,J.maskCost_swap ⊥ (id:A → A) a id t,J.maskCost_fresh A a t,
    J.freshCost_single A x] with u zero swap tail one
  change J.freshCost A a u + J.maskCost (View.read ⊥ (id:A → A) a) Shares.base t u =
    J.freshCost A t u + _ at swap
  rw [zero,tail] at swap
  change J.freshCost A a u = _ at one
  unfold cons a at *
  linarith only [swap,one]

section
variable (ih : ∀ t : ι → Finset Plane, ∀ᶠ u in G, J.freshCost A t u = value A (mask t))
include ih

private lemma fresh_tail (x : Finset Plane) (t : ι → Finset Plane) :
    ∀ᶠ u in G, J.maskCost (View.copies x (id:A → A)) id t u =
      value A (mask t) - J.freshCost A (cons x t) u := by
  filter_upwards [J.maskCost_copies A x t,ih t] with u h e
  rw [h,e]; rfl

private lemma le_freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    ∀ᶠ u in G, value A (mask (cons x t)) ≤ J.freshCost A (cons x t) u := by
  let s (i : ι) := t i ∪ x
  have he : ∀ᶠ u in G, J.freshCost A (cons x s) u = value A (span x) := by
    exact J.fresh_head A x s (fun _ => span_mono Finset.subset_union_right)
  filter_upwards [J.fresh_tail A ih x t,J.fresh_tail A ih x s,he,
    J.maskCost_group (View.copies x (id:A → A)) id ih (s:=t) (t:=s)
      (fun i => ⟨i,span_mono Finset.subset_union_left⟩)] with u l r e h
  have hs : mask s = mask t ⊔ span x := mask_union_span t x
  rw [l,r,e,hs,sup_comm] at h
  rw [mask_cons]
  linarith only [h,value_modular A (span x) (mask t)]

private lemma freshCost_cons_le_convex (x : Finset Plane) (t : ι → Finset Plane)
    (y : Finset Plane) (hy : mask t = span y) :
    ∀ᶠ u in G, J.freshCost A (cons x t) u ≤ value A (mask (cons x t)) := by
  have hg : ∀ i, ∃ j : Unit, span ((fun _ => y) j) ≤ span (t i) :=
    fun i => ⟨(),hy ▸ mask_le t i⟩
  filter_upwards [J.fresh_tail A ih x t,J.maskCost_group (View.copies x (id:A → A)) id ih hg,
    J.maskCost_single A (View.copies x (id:A → A)) id y,J.center_copies_value A x,
    J.center_copies_value A (x ∪ y)] with u e h m v w
  rw [e,m,← View.copies_union,v,w,span_union,← hy] at h
  rw [mask_cons]
  linarith only [h,value_modular A (span x) (mask t)]

private lemma freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    ∀ᶠ u in G, J.freshCost A (cons x t) u = value A (mask (cons x t)) := by
  let := Fintype.ofFinite ι
  let z := omitSums t
  let y := sums t Finset.univ
  have eq : mask t + span z = span y := mask_plus_omit t
  have half : (0 : ℝ) ≤ 1/2 := by norm_num
  have eq' : mask (scaleSites (shift z ∘ t) (1/2)) = span (y.image ((1/2:ℝ) • ·)) := by
    rw [show mask (scaleSites _ _) = _ from mask_image_smul (shift z ∘ t) half,
        mask_shift,eq,span_image_smul _ half]
  have ec : scaleSites (shift z ∘ cons x t) (1/2) =
      cons ((shift z x).image ((1/2:ℝ) • ·)) (scaleSites (shift z ∘ t) (1/2)) := by
    funext i; cases i <;> rfl
  have hc : ∀ᶠ u in G, J.freshCost A (fun _ : Unit ⊕ ι => z) u = value A (span z) := by
    rw [show (fun _ : Unit ⊕ ι => z) = cons z (fun _ => z) from
      funext fun i => by cases i <;> rfl]
    exact J.fresh_head A z (fun _ => z) (fun _ => le_rfl)
  filter_upwards [J.le_freshCost_cons A ih x t,J.freshCost_mid_ge A (cons x t) z hc,
    J.freshCost_cons_le_convex A ih ((shift z x).image ((1/2:ℝ) • ·)) _ _ eq']
    with u l h r
  rw [← ec,show mask (scaleSites _ _) = _ from mask_image_smul (shift z ∘ cons x t) half,
      mask_shift,value_scale _ _ half,value_add] at r
  exact le_antisymm (by linarith only [h,r]) l
end

theorem freshCost_eq_value (s : ι → Finset Plane) :
    ∀ᶠ u in G, J.freshCost A s u = value A (mask s) := by
  cases nonempty_fintype ι
  refine Fintype.induction_subsingleton_or_nontrivial
    (P := fun α _ => ∀ [Nonempty α] (s : α → Finset Plane),
      ∀ᶠ u in G, J.freshCost A s u = value A (mask s))
    ι ?_ ?_ s
  · intro α _ _ _ t
    let i := Classical.arbitrary α
    let f : Unit ≃ α := ⟨fun _ => i,fun _ => (),fun _ => rfl,fun _ => Subsingleton.elim ..⟩
    filter_upwards [J.freshCost_equiv A t f,J.freshCost_single A (t i)] with u e h
    rw [← mask_comp t f f.surjective,← e,show t ∘ f = (fun _ : Unit => t i) from rfl,mask_const]
    exact h
  · intro α _ _ ih _ t
    let i := Classical.arbitrary α
    have : Nonempty {j // j ≠ i} :=
      (exists_ne i).elim fun j hj => ⟨⟨j,hj⟩⟩
    specialize ih {j // j ≠ i} (Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
    let g : Unit ≃ {j // j = i} :=
      ⟨fun _ => ⟨i,rfl⟩,fun _ => (),fun _ => rfl,fun j => Subtype.ext j.property.symm⟩
    let f := (Equiv.sumCongr g (.refl {j // j ≠ i})).trans (Equiv.sumCompl (· = i))
    have et : t ∘ f = cons (t i) (t ∘ Subtype.val) := by funext j; cases j <;> rfl
    filter_upwards [J.freshCost_equiv A t f,
      J.freshCost_cons A ih (t i) (t ∘ Subtype.val)] with u eq h
    rw [← mask_comp t f f.surjective,← eq,et]
    exact h

lemma read_ceiling (s : ι → Finset Plane) :
    ∀ᶠ u in G, J.center (View.read ⊥ (id : A → A) s) u - J.baseline A s u ≤
         log (Nat.card A) * (mask s).mass := by
  filter_upwards [J.freshCost_eq_value A s,J.center_bot (E:=A)] with u h e
  rw [freshCost,maskCost,e,sub_zero,value] at h
  exact h.le

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
