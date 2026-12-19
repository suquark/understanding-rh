module
public import RH.Prices.Places.Profiles.OffsetSchema
public import Mathlib.Algebra.MvPolynomial.Basic

/-! One row gives z - X and a second row gives z - X - Y.
A side tap contributes a single variable. Peel off one factor at a time. The entire coefficient
algorithm takes just a row list, integer input and natural degrees. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis DigitLabels
namespace SectorSchema
namespace LinearRow
variable {X I L : Type}

inductive Factor (X : Type) where
  | head (x : X) (z : ℤ)
  | side (x : X)
  | both (x y : X) (z : ℤ)

def drop (a : Labels X) (x : X) (d : X → ℕ) : X → ℕ :=
  letI := a.eq
  fun y => d y - if x = y then 1 else 0

def entry (a : Labels X) : List (Factor X) → (X → ℕ) → ℤ
  | [],d => if a.all.all (fun x => d x == 0) then 1 else 0
  | .side x :: t,d =>
      if d x = 0 then 0 else entry a t (drop a x d)
  | .head x z :: t,d =>
      z * entry a t d - (if d x = 0 then 0 else entry a t (drop a x d))
  | .both x y z :: t,d =>
      z * entry a t d - (if d x = 0 then 0 else entry a t (drop a x d))
        - (if d y = 0 then 0 else entry a t (drop a y d))

variable {R : Type} [CommRing R]

noncomputable def poly : Factor X → MvPolynomial X R
  | .head x z => MvPolynomial.C (z : R) - MvPolynomial.X x
  | .side x => MvPolynomial.X x
  | .both x y z => MvPolynomial.C (z : R) - MvPolynomial.X x - MvPolynomial.X y

theorem drop_eq (a : Labels X) (x : X) (d : X →₀ ℕ) :
    drop a x d = (fun y => (d - Finsupp.single x 1 : X →₀ ℕ) y) := by
  let := a.eq
  funext y
  simp only [drop,Finsupp.tsub_apply,Finsupp.single_apply]

theorem empty_iff (a : Labels X) (d : X →₀ ℕ) :
    a.all.all (fun x => d x == 0) = true ↔ 0 = d := by
  rw [List.all_eq_true]
  refine ⟨fun h => Finsupp.ext fun x => (beq_iff_eq.mp (h x (a.cover x))).symm,?_⟩
  rintro rfl x _
  exact beq_iff_eq.mpr rfl

theorem correct (a : Labels X) (l : List (Factor X)) (d : X →₀ ℕ) :
    ((entry a l d):R) = (l.map poly).prod.coeff d := by
  let := a.eq
  induction l generalizing d with
  | nil =>
    simp only [entry,List.map_nil,List.prod_nil,MvPolynomial.coeff_one,
      empty_iff,apply_ite Int.cast,Int.cast_zero,Int.cast_one]
  | cons f l ih =>
    have shifted (x : X) :
        ((if d x = 0 then 0 else entry a l (drop a x d) : ℤ) : R) =
        (MvPolynomial.X x * (l.map poly).prod : MvPolynomial X R).coeff d := by
      simp only [MvPolynomial.coeff_X_mul',drop_eq,Finsupp.mem_support_iff]
      by_cases h : d x = 0
      · simp [h]
      · simpa only [ite_eq_right h, ite_eq_left h, ne_eq] using ih (d - Finsupp.single x 1)
    cases f with
    | side x => exact shifted x
    | head x z =>
      simp only [entry,List.map_cons,List.prod_cons,poly,sub_mul,MvPolynomial.coeff_sub,
        MvPolynomial.coeff_C_mul,Int.cast_sub,Int.cast_mul,ih,shifted]
    | both x y z =>
      simp only [entry,List.map_cons,List.prod_cons,poly,sub_mul,MvPolynomial.coeff_sub,
        MvPolynomial.coeff_C_mul,Int.cast_sub,Int.cast_mul,ih,shifted]

end LinearRow
end SectorSchema
end
