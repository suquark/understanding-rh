module
public import RH.Geometry.Sharing.Polygon.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An old index h is known at a and b. The equation g=h+u-v
makes (g-h)² a sum of three local integer weights. At weight zero
one obtains both the requested copy g and a free wire u=v. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope PriceDescent Window
open Filter Topology Real
open scoped Classical RealInnerProductSpace
namespace PlanarPrice


variable {E K : Type} [Field K] [Finite E] {V : View Plane E}
    {Ω : Type*} {G : Filter Ω} (P : PPrice K G) {a b c : Plane}
    {m : ℕ} [NeZero m] (h : E → Fin m)

abbrev Cards (m : ℕ) := (Fin m × Fin m) × Fin m

def layout (a b c : Plane) (m : ℕ) : Layout Plane (Cards m) :=
  ((Layout.atom a _).prod (Layout.atom b _)).prod (Layout.atom c _)

def slots (V : View Plane E) (a b c : Plane) (m : ℕ) :=
  V.prod (layout a b c m).view

def introduce (x : E × Fin m) : E × Cards m := (x.1, (x.2,x.2), h x.1)

def keep (x : E × Cards m) := x.2.2=h x.1 ∧ x.2.1.1=x.2.1.2

def cost (i : Fin 3) (x : E × Cards m) : ℤ :=
  let d : ℤ := (h x.1).val
  let u : ℤ := x.2.1.1.val
  let v : ℤ := x.2.1.2.val
  let g : ℤ := x.2.2.val
  ![-d^2-2*d*u,2*d*v,g^2] i

def digits (i : Fin 3) (x : E × Cards m) : ℕ :=
  ![m-1-(h x.1).val + (m-1-x.2.1.1.val),x.2.1.2.val,x.2.2.val] i

omit [Finite E] [NeZero m] in
theorem steps (ha : V.Has a h) (hb : V.Has b h) (c : Plane) (i : Fin 3) :
    ∃ p ∈ ({a,b,c} : Finset Plane),
      (slots V a b c m).Has p (digits h i) ∧ (slots V a b c m).Has p (cost h i) := by
  fin_cases i
  · refine ⟨a,by simp,?_,?_⟩ <;> intro x y e
    all_goals
      have l : x.2.1.1=y.2.1.1 := e.2.1.1 rfl
      simp [digits,cost,ha e.1,l]
  · refine ⟨b,by simp,?_,?_⟩ <;> intro x y e
    all_goals
      have l : x.2.1.2=y.2.1.2 := e.2.1.2 rfl
      simp [digits,cost,hb e.1,l]
  refine ⟨c,by simp,?_,?_⟩ <;> intro x y e
  all_goals
    have l : x.2.2=y.2.2 := e.2.2 rfl
    simp [digits,cost,l]

abbrev aim (m : ℕ) := 2*(m-1)

omit [Finite E] [NeZero m] in
theorem gap (x : E × Cards m) (hx : ∑ i, digits h i x = aim m) :
    (∑ i,cost h i x) = ((x.2.2.val:ℤ)-(h x.1).val)^2 := by
  simp [digits,aim,Fin.sum_univ_succ] at hx
  have diff : (x.2.2.val:ℤ) = (h x.1).val + x.2.1.1.val - x.2.1.2.val := by omega
  simp [cost,Fin.sum_univ_succ]
  rw [diff];ring

omit [Finite E] [NeZero m] in
theorem accept (x : E × Cards m) :
    keep h x ↔ (∑ i,digits h i x) = aim m ∧ ∑ i,cost h i x = 0 := by
  constructor
  · intro e
    have t : (∑ i,digits h i x) = aim m := by
      simp [digits,aim,Fin.sum_univ_succ,e.1,e.2]
      omega
    exact ⟨t,by rw [gap h x t,e.1];simp⟩
  rintro ⟨e,w⟩
  rw [gap h x e,sq_eq_zero_iff,sub_eq_zero] at w
  simp [digits,aim,Fin.sum_univ_succ] at e
  unfold keep
  constructor <;> omega

omit [NeZero m] in
lemma saved (a b c : Plane) (T : E → K) :
    (slots V a b c m).IRes (Family.disc (trivAV_ultra K))
      (select (tmul T (1: Cards m → K)) (keep h))
      ((V ⊔ View.copy c h).prod (letter {a,b} (Fin m))) (tmul T 1) := by
  apply encode (l:=introduce h)
  · intro x y e
    exact Prod.ext (congrArg (fun p : E × Cards m => p.1) e) (congrArg (fun p : E × Cards m => p.2.1.1) e)
  · intro x
    exact ⟨fun e => ⟨(x.1,x.2.1.1),Prod.ext rfl (Prod.ext (Prod.ext rfl e.2) e.1.symm)⟩,
      by rintro ⟨y,rfl⟩;exact ⟨rfl,rfl⟩⟩
  · intro d x y e
    refine ⟨⟨e.1,e.2.2⟩,fun h => ?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact h.elim e.2.1.1 e.2.1.2
  intro x; simp [introduce,tmul]

end PlanarPrice
end
