import Supplement.Sector.TicketCompiler
import Supplement.Sector.TicketBill

/-! Small checks of integer coefficients, complete sectors and rational costs.
The minus sign is part of the ordinary coefficient, including on the diagonal. -/
open Certified Certified.Watch

namespace TicketInput.Check

-- For a given constant b, multiply the previous coefficient list by b-Y.
-- This independent recurrence checks the closed formula on small powers.
private def expand (b : ℤ) : ℕ → ℕ → ℤ
  | 0, d => if d = 0 then 1 else 0
  | p+1, 0 => b*expand b p 0
  | p+1, d+1 => b*expand b p (d+1) - expand b p d

private def agrees (z : ℤ) (constants : List ℤ) : Bool :=
  constants.zipIdx.all fun ⟨b,j⟩ =>
    (List.range 5).all fun p =>
      (List.range (p+3)).all fun d => entry z j p d == expand b p d

#guard agrees 5 [5,10,5,0]
#guard agrees 7 [7,21,35,0]
#guard agrees 11 [11,55,330,165]
#guard agrees (-3) [-3,6,15,45]
#guard agrees 0 [0,0,0,0]
#guard entry 5 3 1 1 == -1 && entry 5 3 2 2 == 1
#guard entry 5 3 1 0 == 0 && entry 5 3 1 2 == 0
#guard entry 11 2 2 1 == -660

-- Read Y₀² Y₁ Y₂⁰ from (10-Y₀)² (35-Y₁)² (11-Y₂).
private def sample (d : Fin 3 → ℕ) :=
  coeff (fun i (_ : Unit) => ![5,7,11] i) ![1,2,0] () ![2,2,1] d

#guard sample ![2,1,0] == -770
#guard sample ![1,1,0] == 15400
#guard sample ![3,0,0] == 0
#guard sample ![2,2,1] == -1
#guard coeff (fun _ : Fin 0 => fun _ : Unit => 3) (fun _ => 4) ()
  (fun _ => 0) (fun _ => 0) == 1

end TicketInput.Check

namespace TicketInput.CheckPlacement

private def both : Placed (Fin 2) where
  sites := {![0,0], ![1,0]}
  color _ i := i.val

private def single : Placed (Fin 3) where
  sites := {![0,0]}
  color _ i := i.val % 2

private def coords (c : RawCode) : List (ℚ × ℚ) :=
  List.ofFn fun i => (c.site i 0, c.site i 1)

private def rows (c : RawCode) : List (List ℕ × ℚ) :=
  List.ofFn fun j => (List.ofFn fun i => c.color i j, c.coeff j)

-- Test the computed entries, independently of the ordering of the two sites.
private def diagonal := both.code fun _ => 1
#guard diagonal.m == 2 && diagonal.n == 4
#guard (coords diagonal).contains (0,0) && (coords diagonal).contains (1,0)
#guard [([0,0],1), ([0,1],0), ([1,0],0), ([1,1],1)].all (rows diagonal).contains

-- A repeated observation must receive both weights, even when they cancel.
private def repeated := single.code fun _ => 1
private def cancel := single.code ![3,7,-3]
#guard repeated.m == 1 && repeated.n == 2 && coords repeated == [(0,0)]
#guard [([0],2), ([1],1)].all (rows repeated).contains
#guard cancel.n == 2 && [([0],0), ([1],7)].all (rows cancel).contains


-- At degree 1, the coefficient in (binom(z,2)-Y)^2 is -2*binom(z,2).
private def digit (i : Fin 3) : ℤ :=
  coeff (fun _ : Unit => ![5,7,11]) (fun _ => 1) i (fun _ => 2) (fun _ => 1)

private def measured := single.code digit
#guard List.ofFn digit == [-20,-42,-110]
#guard measured.n == 2 && [([0],-130), ([1],-42)].all (rows measured).contains

end TicketInput.CheckPlacement

namespace TicketAmounts.Check

-- The front and back intercepts have different magnitudes. At D=4,
-- the two scores are -log b and -2 log b. The reference uses 3 log b.
private def exampleRow := shapeAt (1/4) (1/2) (1/2) 1
private def exampleBill := exampleRow.bill 4 (3/2) (by norm_num)
private def nextBill := exampleRow.bill 4 (5/4) (by norm_num)
private def exampleProfile : TicketInput.Profile Unit where
  tap _ := site exampleRow.tap
  row _ := site exampleRow.row
  tapCost _ := score exampleRow.front 4 (3/2) (by norm_num)
  rowCost _ := score exampleRow.back 4 (3/2) (by norm_num)

#guard exampleRow.ξ == 3/4 && exampleRow.ξ.den == 4
#guard exampleBill.base == 27/19 && exampleBill.degree == 1
#guard nextBill.base == 125/61 && nextBill.degree == 1
#guard (exampleProfile.tapCost ()).base == 2/3 && (exampleProfile.rowCost ()).base == 4/9
#guard exampleProfile.tap () 0 == 3/4 && exampleProfile.row () 0 == -1/4
#guard exampleProfile.tap () 1 == 0 && exampleProfile.row () 1 == 0

-- On [1,4] the two input rows use front endpoints 1 and 2.
#guard (shapeAt 1 2 1 4).ξ == 5/2 && (shapeAt 1 2 2 4).ξ == 3
#guard (shapeAt 1 2 1 4).retained.ξ == 3 && (shapeAt 1 2 2 4).retained.ξ == 4
#guard (shapeAt 1 2 2 3).retained.ξ == 3
#guard (shapeAt 1 2 4 5).retained.ξ == 5
#guard (highShape 2).retained.ξ == (highShape 2).ξ
#guard (highShape 2).ξ == 1/32 && (highShape 2).front.den == denominator 2 && denominator 2 == 256
#guard (highShape 2).tap == 1/4 && (highShape 2).row == 0
private def outputBill := (highShape 2).bill 256 (3/2) (by norm_num)
#guard outputBill.base == 6561/6305 && outputBill.degree == 4

private abbrev ExampleBits := (Σ i : Fin 3, Fin i.val) ⊕ Fin 1 × Fin 3
#guard (listing ExampleBits).length == 6
#guard (amountList (fun _ => ExactPrice.Amount.ofNat 2) (listing ExampleBits)).base == 64

-- Two copies, one axis, total power 2 and total row degree 1.
-- The power can split three ways and the row degree two ways. A degree
-- on a copy with power zero contributes zero to the complete array.
private def issuedAt (N p d : ℕ) :=
  TicketInput.issueSector (L:=Unit) ⟨∅,fun _ _ => 0⟩ exampleProfile
    (TicketInput.coeff (fun _ _ => 5) (fun _ => 1)) N (fun _ => p) (fun _ => d)

private def printed := issuedAt 2 2 1

#guard printed.1.m == 3 && printed.1.n == 6
#guard ((List.ofFn printed.1.coeff).mergeSort) == [-20,-20,-10,-10,0,0]
#guard printed.2.base == 16/81 && printed.2.degree == 1

-- The Y term in one power has coefficient -1. With fewer powers than row
-- degrees every distribution vanishes, including across two copies.
#guard List.ofFn (issuedAt 1 1 1).1.coeff == [-1]
#guard (issuedAt 2 1 2).1.n == 6 && (List.ofFn (issuedAt 2 1 2).1.coeff).all (· == 0)
#guard List.ofFn (issuedAt 0 0 0).1.coeff == [1]

end TicketAmounts.Check
