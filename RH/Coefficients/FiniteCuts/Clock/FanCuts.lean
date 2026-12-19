module
public import RH.Coefficients.FiniteCuts.Splitting.Regions
public import RH.Digits.Recovery.Splitting.Basic
public import Mathlib.LinearAlgebra.Matrix.Module
public import RH.Digits.Corrections.Polynomial.API

/-! Angular cuts as actual endomorphisms of the polynomial algebra.
Successive differences telescope even for repeated slopes. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Planar
open Tables Clock
variable {R L X J : Type} [CommRing R] [Fintype L] [Encodable L] [Encodable J]
    {E : Tables.Run R L X J} {C : Type} [Fintype C]

structure FanMaps (E : Tables.Run R L X J) (cone : C → Set Plane) where
  proj : C → Module.End R (Form R L)
  sum_proj : ∀ x, ∑ i, proj i x = x
  respect : ∀ (i : C) {a : ℕ} {x : Form R L} {F : Set Plane},
    inside E a x F → inside E a (proj i x) (F ∩ cone i)

variable {n : ℕ} {fan : Fan n}

structure WallList (E : Tables.Run R L X J) (fan : Fan n) where
  base : J
  atRay : Fin (n+1) → J
  first : E.lines base = ⟨fan.x,0,le_rfl⟩
  ray : ∀ j, E.lines (atRay j) = ⟨fan.y - fan.cut j • fan.x,0,le_rfl⟩

namespace WallList

variable (d : WallList E fan)

def index (k : ℕ) : J := if h : k < n+1 then d.atRay ⟨k,h⟩ else d.base

def rest : ℕ → Module.End R (Form R L)
 | 0 => takeRight R L d.base
 | k+1 => (takeRight R L (d.index k)).comp (rest k)

def piece : Fan.Bin n → Module.End R (Form R L)
 | .back => takeLeft R L d.base
 | .low => d.rest 0 - d.rest 1
 | .mid i => d.rest (i.val+1) - d.rest (i.val+2)
 | .high => d.rest (n+1)

omit [Encodable J] [Encodable L] [Fintype L] in
private def bins (n : ℕ) : Option (Option (Option (Fin n))) ≃ Fan.Bin n where
  toFun
    | none => .back
    | some none => .low
    | some (some none) => .high
    | some (some (some i)) => .mid i
  invFun
    | .back => none
    | .low => some none
    | .high => some (some none)
    | .mid i => some (some (some i))
  left_inv := by rintro (_|_|_|i) <;> rfl
  right_inv := by intro x; cases x <;> rfl

theorem sum (x : Form R L) : ∑ i, d.piece i x = x := by
  have telesc : (∑ i : Fin n, (d.rest (i.val+1) x - d.rest (i.val+2) x)) =
      d.rest 1 x - d.rest (n+1) x := by
    rw [Fin.sum_univ_eq_sum_range (fun k => d.rest (k+1) x - d.rest (k+2) x)]
    exact Finset.sum_range_sub' (fun k => d.rest (k+1) x) n
  rw [← Equiv.sum_comp (bins n) (fun i => d.piece i x)]
  simp only [Fintype.sum_option]
  change d.piece .back x + (d.piece .low x + (d.piece .high x +
    ∑ i : Fin n, d.piece (.mid i) x)) = x
  simp only [piece,LinearMap.sub_apply]
  rw [telesc]
  have h : takeLeft R L d.base x + d.rest 0 x = x := pieces d.base x
  exact (show _ = takeLeft R L d.base x + d.rest 0 x from by abel).trans h

variable {x : Form R L} {F : Set Plane} {a : ℕ}

theorem rest_bound (h : inside E a x F) (k : ℕ) :
    inside E a (d.rest k x) (F ∩ {z | 0 ≤ ⟪fan.x,z⟫}) := by
  induction k with
  | zero =>
    have u := (h.cut d.base).2
    rw [d.first] at u
    exact u.mono (by simp [Scene.Line.hi])
  | succ k ih =>
    exact (ih.cut (d.index k)).2.mono inter_subset_left

theorem left_bound (h : inside E a x F) (i : Fin (n+1)) :
    inside E a ((d.rest i.val - d.rest (i.val+1)) x)
      (F ∩ {z | ⟪fan.y,z⟫ ≤ fan.cut i * ⟪fan.x,z⟫}) := by
  have v : d.index i.val = d.atRay i := by unfold index; rw [dite_eq_left i.isLt]
  have u := ((d.rest_bound h i.val).cut (d.atRay i)).1
  rw [d.ray] at u
  rw [LinearMap.sub_apply,rest,LinearMap.comp_apply,v]
  apply u.mono
  rintro z ⟨⟨hz,_⟩,hz'⟩
  refine ⟨hz,?_⟩
  simpa only [Scene.Line.lo,mem_ofPred_eq,zero_mul,inner_sub_left,real_inner_smul_left,
    sub_nonpos] using hz'

theorem right_bound (h : inside E a x F) (i : Fin (n+1)) :
    inside E a (d.rest (i.val+1) x)
      (F ∩ {z | 0 ≤ ⟪fan.x,z⟫ ∧ fan.cut i * ⟪fan.x,z⟫ ≤ ⟪fan.y,z⟫}) := by
  have v : d.index i.val = d.atRay i := by unfold index; rw [dite_eq_left i.isLt]
  have u := ((d.rest_bound h i.val).cut (d.atRay i)).2
  rw [d.ray] at u
  rw [rest,LinearMap.comp_apply,v]
  apply u.mono
  rintro z ⟨⟨hz,hx⟩,hz'⟩
  refine ⟨hz,hx,?_⟩
  simpa only [Scene.Line.hi,mem_ofPred_eq,zero_mul,inner_sub_left,real_inner_smul_left,
    sub_nonneg] using hz'

theorem previous (k : ℕ) {H : Set Plane}
    (ok : inside E a (d.rest k x) H) :
    inside E a ((d.rest k - d.rest (k+1)) x) H := by
  rw [LinearMap.sub_apply,rest,LinearMap.comp_apply]
  have hh := (ok.cut (d.index k)).1.mono inter_subset_left
  exact hh

def maps : FanMaps E fan.cover where
  proj := d.piece
  sum_proj := d.sum
  respect i a x F h := by
    have aux (j : Fin (n+1)) : inside E a ((d.rest j.val - d.rest (j.val+1)) x)
        (F ∩ {z | 0 ≤ ⟪fan.x,z⟫}) :=
      d.previous j.val (d.rest_bound h j.val)
    cases i with
    | back =>
      have u := (h.cut d.base).1
      rw [d.first] at u
      exact u.mono (by simp [Fan.cover, Scene.Line.lo])
    | low =>
      change inside E a ((d.rest 0 - d.rest 1) x) _
      apply ((aux 0).meet (d.left_bound h 0)).mono
      exact fun z hz => ⟨hz.1.1,hz.1.2,hz.2.2⟩
    | mid i =>
      have hi := d.previous (i.val+1) (d.right_bound h i.castSucc)
      change inside E a ((d.rest (i.val+1) - d.rest (i.val+2)) x) _
      apply (hi.meet (d.left_bound h i.succ)).mono
      exact fun z hz => ⟨hz.1.1,hz.1.2.1,hz.1.2.2,hz.2.2⟩
    | high => exact d.right_bound h (Fin.last _)


end WallList
end Planar
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
