module
public import Mathlib.Algebra.Field.Rat
public import RH.Tensor.Cost.Tensor
public import RH.Tensor.Layout.Restrictions

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace Certified.RationalRead

/-- One matrix at each site in a finite list, times a scalar. Sites may repeat.
Use the same product over the rationals and over a prime field. -/
structure Kernel (S X Y : Type) (A : Type := ℚ) where
  m : ℕ
  site : Fin m → S
  factor : Fin m → X × Y → A
  scalar : A

variable {S X Y A K : Type} [Field A] [DecidableEq A] [Field K] [Fintype X] [Fintype Y]

namespace Kernel

def entry (u : Kernel S X Y A) (i : X × Y) : A :=
  u.scalar * ∏ j, u.factor j i

def localOK (u : Kernel S X Y A) (a : S → X → X → Bool) (b : S → Y → Y → Bool) : Bool :=
  decide (∀ j : Fin u.m, ∀ i k : X × Y,
    a (u.site j) i.1 k.1 = true → b (u.site j) i.2 k.2 = true → u.factor j i = u.factor j k)

def check (u : Kernel S X Y A) (a : S → X → X → Bool) (b : S → Y → Y → Bool)
    (z : X → A) (y : Y → A) : Bool :=
  u.localOK a b && decide (∀ j, y j = ∑ i, z i * u.entry (i,j))

variable (w : A ≃+* K) (L : Layout S X) (M : Layout S Y)
    (a : S → X → X → Bool) (b : S → Y → Y → Bool)
    (ha : ∀ s i j, a s i j = true ↔ L.rel s i j)
    (hb : ∀ s i j, b s i j = true ↔ M.rel s i j)
include ha hb

omit [Field A] in
theorem local_iff (u : Kernel S X Y A) :
    u.localOK a b = true ↔ ∀ j, (L.prod M).At (u.site j) (u.factor j) := by
  simp only [localOK, decide_eq_true_eq, ha, hb, Layout.At, Layout.prod]
  simp only [and_imp]

theorem pure (u : Kernel S X Y A) (ok : u.localOK a b = true) :
    (L.prod M).Pure (w ∘ u.entry) := by
  have h := (local_iff L M a b ha hb u).mp ok
  exact ((Layout.pure_const (L.prod M) u.scalar).mul
    (Layout.pure_prod (s:=Finset.univ) fun j _ => (h j).pure)).hom w

theorem complete (f : X × Y → K) (h : (L.prod M).Pure f) :
    ∃ u : Kernel S X Y A, u.localOK a b = true ∧ w ∘ u.entry = f := by
  classical
  obtain ⟨F,c,g,loc,eq⟩ := h
  let e := F.equivFin.symm
  let u : Kernel S X Y A := ⟨F.card,fun j => e j,
    fun j i => w.symm (g (e j) i),w.symm c⟩
  refine ⟨u,(local_iff L M a b ha hb u).mpr ?_,?_⟩
  · exact fun j i k rel => congrArg w.symm (loc _ i k rel)
  · funext i
    simp only [Function.comp_apply,entry,u,map_mul,map_prod,w.apply_symm_apply,eq]
    refine congrArg (c * ·) ?_
    refine (Equiv.prod_comp e (fun j => g j i)).trans ?_
    simpa only [Finset.attach_eq_univ] using Finset.prod_attach F (fun j => g j i)

theorem check_iff (u : Kernel S X Y A) (z : X → A) (y : Y → A) :
    u.check a b z y = true ↔ (∀ j, (L.prod M).At (u.site j) (u.factor j)) ∧
      ∀ j, w (y j) = ∑ i, w (z i) * w (u.entry (i,j)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, local_iff L M a b ha hb]
  refine and_congr_right' (forall_congr' fun j => ?_)
  exact (w.injective.eq_iff (a:=y j) (b:=∑ i, z i * u.entry (i,j))).symm.trans
    (by rw [map_sum]; simp only [map_mul])

end Kernel

theorem res_iff (w : A ≃+* K) (L : Layout S X) (M : Layout S Y)
    (z : X → A) (y : Y → A)
    (a : S → X → X → Bool) (b : S → Y → Y → Bool)
    (ha : ∀ s i j, a s i j = true ↔ L.rel s i j)
    (hb : ∀ s i j, b s i j = true ↔ M.rel s i j) :
    (Raw.of L (w ∘ z)).obj.Res (Raw.of M (w ∘ y)).obj ↔
      ∃ u : Kernel S X Y A, u.check a b z y = true := by
  change L.Res (w ∘ z) M (w ∘ y) ↔ _
  rw [Layout.res_iff]
  constructor
  · rintro ⟨f,h,eq⟩
    obtain ⟨u,ok,rfl⟩ := Kernel.complete w L M a b ha hb f h
    exact ⟨u,(u.check_iff w L M a b ha hb z y).mpr ⟨(u.local_iff L M a b ha hb).mp ok,eq⟩⟩
  rintro ⟨u,good⟩
  obtain ⟨loc,eq⟩ := (u.check_iff w L M a b ha hb z y).mp good
  exact ⟨_,u.pure w L M a b ha hb ((u.local_iff L M a b ha hb).mpr loc),eq⟩

end Certified.RationalRead
end
