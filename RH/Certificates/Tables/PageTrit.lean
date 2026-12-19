module
public import RH.Certificates.Tables.PageTask
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead

namespace RawLabel
variable {m k : ℕ}

def assignment (r : Fin (k^m)) : Fin m → Fin k :=
  (@finFunctionFinEquiv k m).symm r

def label (u : Fin m → Grid) (k : ℕ) : RawCode where
  n := k^m
  m := m
  site := u
  color i r := (assignment r i).val
  coeff r := if ∀ i j, assignment r i = assignment r j then 1 else 0
  ok := by
    constructor
    · intro a b h
      apply (@finFunctionFinEquiv k m).symm.injective
      exact funext fun i => Fin.ext (h i)
    intro _ v
    refine ⟨finFunctionFinEquiv (fun i => assignment (v i) i),?_⟩
    intro i
    simp [assignment]

def values (K : Type) [Field K] (m k : ℕ) (r : Fin (k^m)) : K :=
  if ∀ i j, assignment r i = assignment r j then 1 else 0

variable {I A : Type}


theorem realize (K : Type) [Field K] [Finite I] [Finite A] (u : Fin m → Grid) (f : I → Plane)
    (h : Fin m ≃ I) (v : Fin k ≃ A) (hu : ∀ i, Survey.site (u i) = f (h i)) :
    (Raw.of ((label u k).layout.map Survey.site) (values K m k)).obj =
      (Raw.label K f A).obj := by
  let e : Fin (k^m) ≃ (I → A) :=
    (@finFunctionFinEquiv k m).symm.trans (Equiv.arrowCongr h v)
  refine Raw.obj_eq.mpr (.inl ⟨e,?_,?_⟩)
  · intro p i j hij a ha
    obtain ⟨r,rfl⟩ := h.surjective a
    have eq : assignment i r = assignment j r := Fin.ext
      (hij (u r) ((hu r).trans ha.symm) r rfl)
    change v (assignment i (h.symm (h r))) = v (assignment j (h.symm (h r)))
    rw [Equiv.symm_apply_apply,eq]
  intro i'
  let i : Fin (k^m) := i'
  have same : (∀ a b, e i a = e i b) ↔ (∀ r s, assignment i r = assignment i s) := by
    constructor
    · intro H r s
      have hh := H (h r) (h s)
      change v (assignment i (h.symm (h r))) = v (assignment i (h.symm (h s))) at hh
      simpa only [Equiv.symm_apply_apply, v.injective.eq_iff] using hh
    exact fun H a b => congrArg v (H (h.symm a) (h.symm b))
  change values K m k i = Tensor.shared I A K (e i)
  unfold values Tensor.shared
  split_ifs with hx hy hz
  · rfl
  · exact (hy (same.mpr hx)).elim
  · exact (hx (same.mp hz)).elim
  · rfl

theorem label_rename {K : Subfield ℂ} (w : ℚ ≃+* K) [Finite I] [Finite A]
    (u : Fin m → Grid) (f : I → Plane) (h : Fin m ≃ I) (v : Fin k ≃ A)
    (hu : ∀ i, Survey.site (u i) = f (h i)) :
    Watch.place ((label u k).obj w) = (Raw.label K f A).obj := by
  have eq : (label u k).tensor w = values K m k := by
    funext i
    change w (if ∀ a b, assignment i a = assignment i b then 1 else 0) = _
    simp [values,apply_ite]
  change (Raw.of ((label u k).layout.map Survey.site) ((label u k).tensor w)).obj = _
  rw [eq]
  exact realize K u f h v hu

end RawLabel

variable {m : ℕ} (f : Fin m → Grid)

def marks := Finset.univ.image f

def gridBit := RawLabel.label f 2

noncomputable section
open scoped Classical

def siteList (inj : Function.Injective f) : Fin m ≃ ↥(sites (marks f)) := by
  refine Equiv.ofBijective (fun r => ⟨Survey.site (f r),Finset.mem_image_of_mem _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩) ⟨?_,?_⟩
  · intro i j h
    apply inj
    have eq : Survey.site (f i) = Survey.site (f j) := congrArg Subtype.val h
    simpa only [site_left] using congrArg index eq
  · rintro ⟨x,h⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨r,rfl⟩

theorem gridBit_eq {K : Subfield ℂ} (w : ℚ ≃+* K) (inj : Function.Injective f) :
    Watch.place ((gridBit f).obj w) = sharedBit K (sites (marks f)) := by
  exact RawLabel.label_rename w f _ (siteList f inj) (Equiv.refl _) (fun _ => rfl)

theorem marks_full (B : Finset Grid) :
    ∃ (m : ℕ) (f : Fin m → Grid), Function.Injective f ∧ marks f = B := by
  let e := (Fintype.equivFin ↥B).symm
  refine ⟨_,fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  ext x
  simp only [marks,Finset.mem_image,Finset.mem_univ,true_and]
  refine ⟨?_,fun h => ⟨e.symm ⟨x,h⟩,by simp⟩⟩
  rintro ⟨i,rfl⟩
  exact (e i).property

end

end Certified.RationalRead
end
