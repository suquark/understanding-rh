import RH.Analysis.PrimeCounts.WindowTail
import RH.Coefficients.Score.PowerShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Calculations in the text. These results have no RH premise.
The small tables illustrate the specified operations, independently
of the size assumptions in the general construction. -/
namespace ReadingExamples

/-- Read a single coordinate of two consecutive integer divisions in §4.
Here b and b' denote the two sums of column entries times their coefficients. -/
theorem consecutive {a x b b' P z z' r r' : ℚ} (hP : P ≠ 0)
    (before : (a-1)*x = b+P*z+r) (after : a*x = b'+P*z'+r') :
    (x+r-r')/P - (z'-z) = (b'-b)/P := by
  apply sub_eq_iff_eq_add.mpr
  rw [div_eq_iff hP, add_mul, div_mul_cancel₀ _ hP]
  linarith only [before, after]

/-- The high bits and the signed quotient of the two-position calculation in §10. -/
theorem quotient :
    let z : ℤ := 7-24
    let v : ℤ := 1010
    let s := (z-v)%1024
    let k := s/8 + 128*((z-v)/1024)
    s = 1021 ∧ s/8 = 127 ∧ (z-v)/1024 = -2 ∧ k = -129 ∧
      (z-v)/8 = k ∧ z-v-8*k = 5 := by decide

/-- For the two arrays with a=N=2, v denotes the signed cross term
in the third column. Each column has two endpoints. -/
theorem column_cost (s R σ v : ℝ) :
    let h := s*R+σ
    2*((h-R)+(h-R)) + ((h-v)+(h+v)) + (h+h) = 8*h-4*R := by
  dsimp
  ring

/-- The first coordinate u=1 attains the infimum for every s in §9. -/
theorem product_at_one (s u : ℝ) :
    max (2*u-2) 0 + max (s-u-2) 0 ≥ max (s-3) 0 ∧
    max (2*(1:ℝ)-2) 0 + max (s-1-2) 0 = max (s-3) 0 := by
  constructor
  · have h : u-1 ≤ max (2*u-2) 0 := by
      linarith only [le_max_left (2*u-2) 0, le_max_right (2*u-2) 0]
    exact max_le (by linarith only [h, le_max_left (s-u-2) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  · rw [show 2*(1:ℝ)-2=0 by norm_num, max_self, zero_add, show s-1-2=s-3 by ring]

theorem margin (N m a c : ℝ) :
    (N-m)*c/2 - (N-(m+a))*c/2 - 15*a*c/32 = a*c/32 := by ring

/-- In the first decomposition of -9, the two shares of 8 have
different next bits. Both can be recovered by subtraction. -/
theorem next_bits :
    let a : ℤ := 27
    let b : ℤ := 13
    ((a+b)%8:ℤ) = 0 ∧ a%4 = 3 ∧ b%4 = 1 ∧
    (((a+b)%8-a%4-b%4)/4)%2 = 1 ∧ a/4%2 = 0 ∧ b/4%2 = 1 := by decide

/-- Compute both coordinates over the integers. The identity for the
bits uses the two coordinates modulo 2. -/
private def responses (l r l' r' : ℤ × ℤ) :=
  ((l.1+r.1)%2, (l.2+r.2)%2, (l'.1+r'.1)%2, (l'.2+r'.2)%2,
    l'.2*r'.2-r.1*l.1, l'.1*r'.1-r.2*l.2)

theorem selected_pairs :
    responses (1,1) (1,0) (1,0) (0,1) = (0,1,1,1,-1,0) ∧
    responses (0,0) (1,0) (0,1) (0,1) = (1,0,0,0,1,0) := by decide

/-- Remainder of the cube when the two prescribed cubes add to 2. -/
theorem cube {R : Type} [CommRing R] (A B : R) (h : A^3+B^3=2) :
    (2-A-B)^3 =
      3*(2-4*A-4*B+2*A^2+4*A*B+2*B^2-A^2*B-A*B^2) := by
  linear_combination -h

/-- The projected sixth power retains the product of the two parts of the split. -/
theorem sixth (y : ℤ) :
    PowerProjection.read 3 6 2 (2+y) (-y) = 9 * (-28 - 4*y - 2*y^2) := by
  norm_num [PowerProjection.read, PowerProjection.factor, Finset.sum_range_succ, Nat.choose]
  ring

/-- Coefficients of 1,Y in a product. -/
private def lin (x y : ℤ × ℤ) := x.1*y.2+x.2*y.1

/-- Apply both integer shifts to the coefficient of Y and undo them in reverse order. -/
theorem updates :
    let x₀ := ((2,1) : ℤ × ℤ)
    let x₁ := ((0,-1) : ℤ × ℤ)
    let start := (2:ℤ)^3 * x₀.2
    let left := fun v => PowerProjection.coeff 3 v 3 1 * lin x₀ x₀
    let right := fun v => PowerProjection.rowcoeff 3 v 0 1 * (-1) * lin x₀ x₁
    let a := start + left (PowerProjection.signed 3)
    let b := a + right (PowerProjection.signed 3)
    let c := b + right (PowerProjection.undo 3)
    [start,a,b,c,c+left (PowerProjection.undo 3)] = [8,4,6,4,8] := by
  decide +kernel


theorem two_splits :
    let R := fun b u : ℤ => 32*b+u
    let S := fun f v : ℤ => 32*f-v
    let Rβ := R 0 21
    let Rα := R 1 1
    let Sβ := S 1 35
    let Sα := S 0 15
    (Rβ,Rα,Sβ,Sα) = (21,33,-3,-15) ∧
    Rα-Rβ = 12 ∧ 18-Rβ-Sα = 12 ∧ Sβ-Sα = 12 ∧ 2*(Rα-Rβ) = 24 := by decide

/-- A failed interval for the two-cell example. Check the endpoints
of its three images and the two different primes at the new scale. -/
theorem intervals :
    let A := (9/7:ℚ)/12
    let B := (18/13:ℚ)/12
    let S := (A+B)/2
    let l := (B-A)/8
    let x := S/5
    (7*A,7*B) = (3/4,21/26) ∧ (11*A,11*B) = (33/28,33/26) ∧
    (13*A,13*B) = (39/28,3/2) ∧ S = 81/728 ∧
    S+l/16-(S-l/16) = (B-A)/64 ∧ x = 81/3640 ∧
    S-l/16 < 5*x ∧ 5*x = S ∧ 5*x < S+l/16 ∧
    3/4 < 43*x ∧ 43*x = 3483/3640 ∧ 43*x < 1 := by norm_num

/-- One output row with k=2. Terms with e>u have zero binomial coefficient. -/
private def entry (y u e : ℕ) := Nat.choose u e * Nat.choose y 2 ^ (u-e)
private def slice (x y : ℕ) := [1,0].map fun e =>
  (List.range 4).map fun u => entry x u e * entry y (3-u) (1-e)

theorem same_sector :
    slice 5 5 = [[0,100,200,300],[300,200,100,0]] ∧
    slice 5 7 = [[0,441,420,300],[1323,420,100,0]] := by decide

/-- After contraction of the paths the cyclic orders are 0,1,2
and 3,4,5. Cross a paired port and advance within its new triple. -/
private def mate (rev : Bool) (i : ℕ) :=
  if rev then 5-i else (i+3)%6

private def walk (rev : Bool) (i : ℕ) :=
  let j := mate rev i
  3*(j/3) + (j+1)%3

theorem face_cycles :
    [0,3,1,5,2,4].map (walk true) = [3,0,5,1,4,2] ∧
    [0,4,2,3,1,5].map (walk false) = [4,2,3,1,5,0] := by decide

/-- The quantitative step used in the common-dilation corollary after selecting v. -/
theorem window_decay {δ x T v : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (far : δ*(x+T) ≤ 2*|x-T|) (mag : |v| = δ/6)
    (sgn : (x-T)*v = -(δ/6)*|x-T|) :
    v+v^2 ≤ 1 ∧ 36*((x-T)*v+x*v^2) ≤ -δ^2*(2*x+3*T) := by
  have hv : v^2 = (δ/6)^2 := by rw [← mag, sq_abs]
  rw [hv, sgn]
  constructor
  · nlinarith only [le_abs_self v, mag, hd', mul_le_mul_of_nonneg_right hd' hd]
  · linarith only [mul_le_mul_of_nonneg_left far hd]

end ReadingExamples
