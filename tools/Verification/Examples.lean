import RH.Finite.Growth
import RH.Tensor.Comparison.Square
import RH.Prices.Height.Powers
import RH.Tensor.Diagonal.Walk
import RH.Prices.Height.Request
import RH.Tensor.Separation.SeparatorConstruction
import RH.Digits.Residues.Rules.IndexSheet
import Lean.Data.Json
import RH.Supplement.Bounds.Demand.LowSize
import RH.Certificates.Detection.RationalProgram
import RH.Tensor.Cost.Sum
import RH.Prices.Derivation.Bands
import RH.Supplement.Certificates.SheetAll
import RH.Supplement.Sectors.WireReady
import RH.Supplement.Rows.Joined
import RH.IntegerTest.IntegerCut
import RH.Geometry.Reflection.Length.MirrorProgram
import RH.Digits.Corrections.Polynomial.Direct
import RH.Prices.Height.RowDigits
import RH.Prices.Program.H17Cover
import RH.Tensor.Crossing.Growth
import RH.Tensor.Crossing.Integral

/-! Small regression tests for individual operations. The table sizes here are
deliberately below the hypotheses of the asymptotic arithmetic results. -/

namespace Verification.Examples

open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open ExactPrice.Payments.Sparse


-- Two coordinates at one site. At level one, the first local question
-- is repeated at each of the three selected primes.
private def source : Sheet.Table :=
  ⟨2, 1, fun _ => 0, fun _ i => i, fun i => if i = 0 then 6 else 10, [2,3,5]⟩

private def inspect (k : ℕ) : Option (ℕ × Bool × ℕ) := do
  let (g, costs) ← Level.compute k [] [source]
  return ((Level.enter k source).tests.length, Certificate.check g costs, costs.length)

#guard inspect 0 == some (0,true,4)
#guard inspect 1 == some (3,true,7)
#guard (Level.compute 1 [] [{source with primes := [1]}]).isNone

-- Keep duplicate requests and check their common rational answer.
open ExactPrice.Payments.Channel ExactPrice.Payments.IssuedLevel

private def noneAsked : GroundInput := ⟨[],[]⟩

#guard Certificate.check (Signal.askAll [] [] 0 noneAsked) (Signal.run [] [] 0 noneAsked)

private def wireTest : Ask := ⟨(0,0),1,by decide⟩
#guard wireTest.precision 0 == 2
#guard Certificate.check (Signal.askAll [] [wireTest,wireTest] 0 noneAsked)
  (Signal.run [] [wireTest,wireTest] 0 noneAsked)

-- For the single entry 6 take global price zero and the local prices
-- -log 2 and -log 3. The two primes account for its full size.
-- Check the supplied values, and reject the all-zero assignment.
open Certified.RationalRead

private def twoPlaces : Sheet.Table :=
  ⟨1,1,fun _ => 0,fun _ _ => 0,fun _ => 6,[2,3]⟩

private def answer (j : Job) (c : Certificate.Column) : Amount :=
  j.order.foldr (fun p a =>
    if c = Certificate.name (atPrime j p j.cell) then (Amount.ofNat p.val.val).scale (-1)
    else a) Amount.zero

private def validate (tests : List Ask) : Option (Bool × Bool × Nat) := do
  let j ← twoPlaces.read
  let g := Signal.askAll [j] tests 0 ⟨[],[]⟩
  let keys := Certificate.keys g
  let ok := Certificate.check g (keys.map (answer j))
  let bad := Certificate.check g (keys.map (fun _ => Amount.zero))
  return (ok,bad,keys.length)

#guard validate [] == some (true,false,3)
#guard validate [wireTest] == some (true,false,8)

-- Take the segment from (0,0) to (1,0). Every diagonal on k letters
-- has k² cells and costs log k. Their sum for k = 1,...,4 is log 24.
#guard ExactPrice.Residue.Room.Length.block 2 5 5 1 = 1
#guard ExactPrice.Residue.Room.Length.decode (Nat.pair 6 4) == (7,4)
#guard
  let f := ExactPrice.Residue.Room.Length.Budget.permutations 2 ![0,![1,0]] 4
  let a := f.calcAt (fun x => .ofNat (Nat.sqrt x.code.n))
  f.vars.map (fun x => x.code.n) == [16,9,4,1] && a.base == 24 && a.degree == 1

-- Measure all three sides of the 3-4-5 triangle with five letters.
-- Three 25-cell columns have half-price (3+5+4) log 5 / 2 = 6 log 5.
section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

#guard
  let f := ExactPrice.Residue.Room.Length.Budget.triangle 5 0 ![3,0] ![0,4]
  let a := f.calcAt (fun x =>
    let pts := (List.finRange x.code.m).map x.code.site
    let d := if pts == [0,![3,0]] then 3 else
      if pts == [![3,0],![0,4]] then 5 else if pts == [![0,4],0] then 4 else 0
    .ofNat (5^d))
  f.vars.map (fun x => (x.code.m,x.code.n)) == [(2,25),(2,25),(2,25)] &&
    a.base == 5^12 && a.degree == 2

end
open ResidueGrowth
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

-- The stations select {5}, {3}, {2,3}. In case of a tie the first
-- station is chosen. An empty selection has logarithmic value zero.
private def band : Restart.Table := {(2,3)}
private def stations : List ℚ := [1/2,2/3,1]
private def prices := stations.map fun x =>
  let a := Grid.quote 1 1 band x
  (x,a.base,a.degree)

#guard prices == [(1/2,625,25),(2/3,9,9),(1,3359232,36)]
-- On this list the common denominator is (2·3·5)². The three
-- exponents are 144 for 5, 200 for 3 and 225 for 2.
private def commonMinimum (xs : List ℚ) :=
  let P := xs.toFinset.biUnion (Grid.primesAt 1 1 band)
  let B := Tally.radical P ^ 2
  (B, xs.argmin fun s => Tally.amount (Grid.primesAt 1 1 band s) B)
#guard commonMinimum stations == (900, some (2/3))
#guard commonMinimum [4,5] == (1, some 4)
-- Exercise the actual station routine on two gaps. Their selected
-- prime sets are {3} and {2}, so the comparison is 3⁸ versus 2⁹.
private def twoGaps : Restart.Table := {(3/4,3/4),(3/2,3/2)}
#guard Grid.stationsFor 1 2 1 1 twoGaps == ({3/4,3/2} : Finset ℚ)
#guard Grid.station 1 2 1 1 twoGaps band == 3/2
#guard Grid.station 1 2 1 1 twoGaps ∅ == 3/4
#guard Grid.station 1 2 1 1 ∅ band == 0
#guard (Ordinary.Listing.readBoth 0 1 0 0 0 3).isNone

-- Integer comparisons: empty prime set, a positive and a negative
-- decision, and equality of two representations of the same number.
private def cutoff (h m : ℕ) :=
  Grid.integerCut 2 1 m (Grid.primesAt 1 1 {((2:ℚ),(h:ℚ))} 1)
#guard cutoff 1 8
#guard cutoff 5 8
#guard !(cutoff 7 8)
#guard cutoff 7 4
#guard Amount.le (Amount.ofNat 2) ⟨4,2,by norm_num,by norm_num⟩
#guard Amount.le ⟨4,2,by norm_num,by norm_num⟩ (Amount.ofNat 2)

-- A three-by-four displacement has length five. With δ = 1 the rounded
-- interval in the numerical test is [3,6]. Equality at the lower end is feasible.
-- The sum imposes x₀ + x₁ = x₁. In the second trial both edges use slot 0.
private def points : Fin 2 → GridApprox.Site :=
  fun i j => if i = 0 then 0 else if j = 0 then 3 else 4

private def wirePrices (merge : Bool) : Certified.Numeric.Trial (Fin 2) 2 where
  edge i j := if merge || (i == j) then 0 else 1
  sums := [(0,1,1)]
  clauses := [(1,[0,1])]
  pairs := [(0,0),(0,1),(1,0),(1,1)]
  covers := by decide

#guard Certified.Numeric.Trial.start points 1 0 1 == 3
#guard ((wirePrices false).page points 1 1 2).reject
#guard !((wirePrices false).page points 1 1 3).reject
#guard ((wirePrices true).page points 1 1 3).reject

-- The same letter appears twice. Submultisets of sizes 0, 1, 2 occur
-- with multiplicities 1, 2, 1. At a single cell with entry 3 the product
-- of the two exponential series has coefficient (1+2+1)·3².
section Clock
open OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Formula Window

private def singleCell : Formula.Grid Unit := ⟨[()], fun _ => 0, 1, 2⟩
private def repeated : Program Unit 1 :=
  Build.mul (Build.expo singleCell) (Build.expo singleCell) {Letter.bit, Letter.bit}

#guard repeated.eval (fun _ _ _ => (3:ℤ)) () () == 36
#guard (balancedTable 1 4 1).card == 84
#guard coefficient 1 1 4 ⟨{Letter.low 0},0,1,false⟩ == 60
#guard coefficient 1 1 4 ⟨{Letter.pad 0},0,1,false⟩ == -30
#guard coefficient 1 1 4 ⟨{Letter.low 0},0,1,true⟩ == 0

-- At equality the fast side keeps the term and the slow side drops it.
#guard Build.keep .fast (2/3) 3 2
#guard !Build.keep .slow (2/3) 3 2
end Clock

-- These dimensions suffice to check every entry of both products
-- for seven choices of the two cutoffs. The size search uses a
-- comparison of integer powers. Test a failure and a success separately.
section Crossing
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Crossing

private def checkProducts (H E P M : ℕ) : Bool :=
  decide (∀ (x y : ↥(states H)) (a b : ↥(states E)),
    (if x=y then (1:ℤ) else 0) * (if a=b then (1:ℤ) else 0) =
      (∑ i : Channel P, firstRow H E x a i * firstCol H E y b i) +
       ∑ j : Channel M, secondRow H E x b j * secondCol H E y a j)

set_option maxHeartbeats 12000000 in
run_cmd do
  unless nextFactor [(2,4,0)] 1 == some (2,4,0) && nextFactor [(1,1,1)] 1 == none do
    throwError "incorrect power comparison for populations 2 and 12"
  unless cutoffs 1 1 3 3 == (1,1,2,2) && cutoffs 1 1 2 2 == (4,4,8,8) do
    throwError "the four tested dimensions do not give the expected cutoffs"
  for (h,e) in [(0,0),(0,1),(1,0)] do
    for p in [:2*(h+e)+1] do
      let m := 2*(h+e)-p
      unless checkProducts h e p m do throwError "wrong product for H={h}, E={e}, P={p}, M={m}"

end Crossing

section DigitTests
open OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
private def digits : Fin 4 → Fin 2 → ℤ :=
  (rowDigits [(0:Fin 2),1] (by decide) (by decide)
    (fun (_:Fin 1) (_:Fin 2) => 1) (fun _ => 1) (fun _ => by decide)
    4 (fun i => if i = 0 then 5 else 3) (by decide)).val

#guard (List.ofFn fun j => List.ofFn (digits j)) == [[1,-1],[0,0],[1,-1],[0,1]]
end DigitTests

end Verification.Examples

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Crossing.Small
open Lean

-- Order by weight, then put (1,1) before (2).
def inputs (h : ℕ) : List ↥(states h) :=
  (List.range (h+1)).flatMap fun n =>
    (List.range (n/2 + 1)).filterMap fun k =>
      let s := unpack (B:=h) (fun i => if i.val = 0 then ⟨(n-2*k)%(h+1),Nat.mod_lt _ (by omega)⟩ else
        if i.val = 1 then ⟨k%(h+1),Nat.mod_lt _ (by omega)⟩ else 0)
      if hs : weight s ≤ h then some ⟨s,mem_states_nat.mpr hs⟩ else none

def keys (h e : ℕ) := (inputs h).product (inputs e)
def labels (p : ℕ) : List (Channel p) := (inputs p).product (List.finRange (p+1))

abbrev Table := Array (Array ℤ)

def tab (h e p : ℕ) (f : ↥(states h) → ↥(states e) → Channel p → ℤ) : Table :=
  ((keys h e).map fun (x,y) => ((labels p).map (f x y)).toArray).toArray

def dot (u v : Table) (i j : ℕ) : ℤ := (Array.zipWith (· * ·) u[i]! v[j]!).foldl (·+·) 0

def part (u v : Table) (cross : Bool) : Table :=
  ((List.range 4).map fun i => ((List.range 4).map fun j =>
    if cross then dot u v (2*(i/2)+j%2) (2*(j/2)+i%2) else dot u v i j).toArray).toArray

def combine (u v : Table) : Table := Array.zipWith (Array.zipWith (· + ·)) u v

def id4 : Table :=
  #[#[1,0,0,0],#[0,1,0,0],#[0,0,1,0],#[0,0,0,1]]
-- The chosen sizes have only parts 1 and 2. Check both coverage and multiplicity.
def complete (h : ℕ) : Bool :=
  (inputs h).length == population h && (inputs h).toFinset == Finset.univ

set_option maxHeartbeats 14000000 in
run_cmd do
  let (h,e,p,m) := cutoffs 1 1 3 3
  unless (h,e,p,m) == (1,1,2,2) do throwError "wrong scale"
  unless [h,e,p,m].all complete do throwError "bad list of partitions"
  let F := tab h e p (firstRow h e)
  unless F.size == 4 && F.all (fun v => v.size == 12) do throwError "bad F"
  let G := tab h e p (firstCol h e)
  unless G.size == 4 && G.all (fun v => v.size == 12) do throwError "bad G"
  let C := tab h e m (secondRow h e)
  unless C.size == 4 && C.all (fun v => v.size == 12) do throwError "bad C"
  let D := tab h e m (secondCol h e)
  unless D.size == 4 && D.all (fun v => v.size == 12) do throwError "bad D"
  let left := part F G false
  let right := part C D true
  let result := combine left right
  unless result == id4 do throwError "wrong sum of the two matrix products"
  IO.println ("crossing-rows " ++ (toJson #[F,G,C,D]).compress)

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Crossing.Small

namespace Verification.LocalBound
open OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open Depth Ledger.Docket.HeightRows

-- The target has entries 2 and 3. Both tested tables have two entries.
-- Compute only the exponent and precision budget. No tensor powers are materialized.
private def exampleBound : ℕ × ℕ × ℕ × ℕ :=
  let m := 2^2+3^2
  let Q := 7
  let B := Nat.clog 4 m + 1
  let first := HeightCount.threshold 2 B Q (2+1) Q
  let localCost := copies (Finset.range 2) (fun _ => 2 * Nat.clog 2 2) Q
  let N := max first localCost + 1
  (first,localCost,N,Certified.FiniteInput.archBits m N + N/Q)

#guard exampleBound == (14175,162,14176,28253)
-- Compute the depth from actual errors. A zero error passes every test.
-- The strict equality case at 2 fails at the very next bit.
private def errorDepth (p cap : ℕ) (error : List ℚ) : Option ℕ :=
  let accepts (k : ℕ) := error.all fun q => decide (padicNorm p q < (2:ℚ)^((1:ℤ)-k))
  if accepts 0 then some (Nat.findGreatest (fun k => accepts k) cap) else none

#guard errorDepth 3 8 [27/5,0] == some 5
#guard errorDepth 3 3 [27/5,0] == some 3
#guard errorDepth 2 7 [8,16] == some 3
#guard errorDepth 2 7 [1,0] == some 0
#guard errorDepth 2 7 [0] == some 7
#guard errorDepth 2 7 [1/2] == none
#guard decide (priceIndices 2 7 = Finset.range 9)
#guard decide (priceIndices 0 7 = {0,1})
#guard decide (priceIndices 3 5 = Finset.range 9)
#guard ((priceIndices 2 7).product (priceIndices 2 7)).card == 81
-- With signed target zero, h = 1/7 and log 2 < 7/10, the initial
-- gap is at most 12h. Round up the fraction K * Q * 7 / (N * 10).
#guard decide ((6000+4200+1470+343 : ℕ) > 2*6000)
private def innerDepth : ℕ :=
  let N := exampleBound.2.2.1
  let K := exampleBound.2.2.2
  2 + (K*7*7+N*10-1)/(N*10)
#guard innerDepth == 12
#guard exampleBound.2.2.1 * innerDepth == 170112
#guard (List.range 12).all fun L => (List.range' 1 16).all fun Q =>
  (List.range (L * Q + 5)).all fun j =>
    decide (j ∈ priceIndices L Q ↔ 2*j ≤ L*Q+2)
end Verification.LocalBound

namespace Verification.GridDepth
open Certified.Watch Certified.RationalRead.LocalBound.FiniteDemand.Visit

-- Three different points with a total coordinate bound of two.
private def sample : Finset Grid := {![0,0], ![1,0], ![0,1]}
#guard sample.card == 3
#guard Budget.span sample == 2
#guard Budget.copies sample 9 == 21
#guard Budget.depth sample 9 256 == 10
#guard Budget.span ({![0,0]} : Finset Grid) == 0
#guard Budget.depth ({![0,0]} : Finset Grid) 9 256 == 1
end Verification.GridDepth

namespace Verification.Binary
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

-- The coefficient indexed by two uses the first and third factors here.
private def mask : Fin 4 → Bool := ![true,false,true,false]
#guard countOnes mask == 2
#guard (onePositions mask).sort == [0,2]
#guard
  let a : BinaryWords (countOnes mask) := ⟨mask, rfl⟩
  let selections := a.read ![11,12,13,14]
  (List.ofFn selections.1, List.ofFn selections.2) == ([11,13], [12,14])
end Verification.Binary

namespace Verification.FiniteCosts
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor
open ExactPrice.Residue.Room.Length

-- Count the edges to each of 32 named neighbours, then record three totals.
example : Nat.card Separator.Round.Stat = 35 := Separator.Round.stat_card
#guard Separator.Round.expn == 109
#guard Separator.roundsBits 1 == 4
#guard Separator.labelExponent 1 == 55809

-- In the first list only two earlier vertices occur. The remaining
-- slots repeat the current vertex. In the second list even the
-- higher multiplicity at vertex 32 cannot change the first 32 names.
#guard ((Separator.scan (fun j : Fin 5 => if j=1 then 7 else if j=3 then 2 else 0) 4 32
  ).toArray.toList.map Fin.val) == [1,3] ++ List.replicate 30 4
#guard ((Separator.scan (fun j : Fin 34 => if j=33 then 0 else if j=32 then 9 else 1) 33 32
  ).toArray.toList.map Fin.val) == List.range 32

-- The two actual endpoints used for the shared two-site label.
#guard ExactPrice.RationalOnly.Request.span ![![0,0],![1,1]] 9 == (14/10,15/10)
#guard ExactPrice.RationalOnly.Request.span ![![1,1],![1,1]] 9 == (0,1/10)
#guard ExactPrice.RationalOnly.Request.span ![![-1,0],![2,4]] 5 == (5,5+1/6)

-- With two inputs per copy and a third of a bit per copy, length 15
-- is the first to pass. Its 31 counts supply every multiple of 15.
#guard polyLength 2 1 3 == 15
#guard polyLength 0 1 1 == 1
#guard (2*15+1)^3 == 29791
#guard decide (2^14 < (2*14+1)^3)
#guard (List.range 11).all fun a => decide (((2*15+1)^a)^3 ≤ (2:ℕ)^(15*a))
#guard firstPower 1 (5*8*3) 96 == 2
#guard firstPower 1 120 (10^18) == 1
#guard firstPower 1 (10*8*5) 320 == 2
#guard firstPower 1 (10*8*5) 400 == 1
#guard (List.range 8).all fun d => (List.range 20).all fun t =>
  (List.range' 1 12).all fun p =>
    let m := firstPower d t p
    decide (0 < m ∧ (m*d+1)^t ≤ 2^(p*m) ∧ (m=1 ∨ 2^(p*(m-1)) < ((m-1)*d+1)^t))
end Verification.FiniteCosts

namespace Verification.CellCount
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Request

-- Each of the three terms can determine the first request.
#guard level 7 1 4 == 7
#guard level 2 3 4 == 9
#guard level 1 1 17 == 11

-- At M=2 the allowance pays for 15 individual copies out of 30.
-- At 16 copies, use three blocks of five and one individual copy.
#guard letterStart 2 5 4 3 == 30
#guard splitCopies 2 5 30 15 == (0,15)
#guard splitCopies 2 5 30 16 == (3,1)
#guard splitCopies 0 5 30 30 == (0,30)
#guard (List.range 31).all fun k =>
  let (n,i) := splitCopies 2 5 30 k
  decide (k = 5*n+i ∧ 2*i ≤ 30 ∧ (n = 0 ∨ 3 ≤ n ∧ 30 ≤ 3*(5*n)))
end Verification.CellCount

namespace Verification.BalancedColumns
open OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

def f (i : Fin 2) (x : Fin 3) : ℚ :=
  if i = 0 then ![1,2,3] x else ![3,-1,2] x
def ρ (i) := rowWeight (f i)
def d : Fin 2 → Fin 3 → ℤ :=
  (rowDigits [0,1,2] (by decide) (by decide) f ρ (fun _ => rowWeight_nonneg _)
    2 (fun _ => 1) (by decide)).val
def c (j : Fin 2) := (2:ℤ)^j.val

#guard [ρ 0,ρ 1] == [1/14,1/14]
#guard List.ofFn c == [1,2]
#guard List.ofFn (fun j => List.ofFn (d j)) == [[1,1,-1],[0,0,1]]
#guard List.ofFn (fun x => ∑ j, c j * d j x) == [1,1,1]
#guard List.ofFn (fun j => ∑ i, ρ i * (∑ x, d j x * f i x)^2) == [0,13/14]
end Verification.BalancedColumns

namespace Verification.WalkExample
open OAI.NumberTheory.Transcendence.Tensor.Diagonal

def line (v : Fin 4) (i : Port) : Fin 4 :=
  if i = 1 then ⟨v.val-1,by omega⟩
  else if i = 0 then ⟨min (v.val+1) 3,by omega⟩ else v
def priority (v : Fin 4) := if v = 0 then 0 else 1
def tree (k : ℕ) := Walk.run priority (fun v => List.ofFn (line v)) k
def table (k : ℕ) := List.ofFn fun v => tree k v
def parents (k : ℕ) := List.ofFn fun v =>
   if v = (0 : Fin 4) then 0 else Walk.uphill (fun i => (tree k (line v i)).2)

def next (d : Fin 5) := if d = 2 then [d] else [d+1]
def key (d : Fin 5) := if d = 2 then 0 else 5 + d.val
def faces (k : ℕ) := List.ofFn (Walk.run key next k)
def circle (k : ℕ) := List.ofFn (Walk.run (fun d : Fin 5 => d.val) (fun d => [d+1]) k)

#guard table 4 == [(0,0),(0,1),(0,2),(0,3)]
#guard parents 4 == [0,1,1,1]
#guard faces 5 == [(2,2),(2,1),(2,0),(2,4),(2,3)]
#guard circle 5 == [(0,0),(0,4),(0,3),(0,2),(0,1)]
#guard Walk.uphill (fun i => if i=0 then 2 else 1) == 1
#guard Walk.run Fin.val (fun _ : Fin 1 => []) 1 0 == (0,0)
#guard (Walk.run Fin.val (fun (_ : Fin 2) => [0,0,0,0]) 2 1) == (0,1)
end Verification.WalkExample

namespace Verification.Trials

open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square

/- Only the choice of length is illustrated. No tensor is enumerated here. -/
#guard energyFactor 4 == 256
#guard branchDenom 4 == 514
#guard Patch.Polygon.depthBound 4 == 4609
#guard Patch.Polygon.blocksAt 4 6 111023 == 1
#guard Patch.Polygon.blocksAt 4 6 111024 == 2
#guard Patch.Polygon.blocksAt 4 6 130000 == 2
#guard (List.range 1401).all fun w =>
  let a := Patch.Polygon.blocksAt 1 6 w
  decide (3*(60*a) ≤ w ∧ w < 3*(60*(a+1)) ∧ (180 ≤ w → w ≤ 2*3*(60*a)))
#guard floorAt 514 2 6 8 == max 9 ((Patch.startExp 19 1 514)/3084+1)

#guard Patch.startExp 19 1 514 == 15934
#guard floorAt 514 2 6 8 == 9

open OAI.NumberTheory.Transcendence.Tensor (powerCap firstPower)
#guard powerCap 1 7 == 49
-- The smallest tree depth for n = b*q and n+1 leaves.
#guard firstPower 10 1 1 == 6
#guard firstPower 1000 1 1 == 14
#guard (List.range 6).all fun d => (List.range 5).all fun t =>
  let cap := powerCap d t
  let k := firstPower d t 1
  decide (0 < k ∧ k ≤ cap ∧ (k*d+1)^t ≤ 2^k ∧
    (1 < k → 2^(k-1) < ((k-1)*d+1)^t) ∧ (cap*d+1)^t ≤ 2^cap)

end Verification.Trials

namespace Verification.SliceExamples
open ExactPrice.Issue (Computation)
open Certified Certified.Watch Certified.RationalRead ExactPrice.Residue

private def sites : Fin 2 → Grid := ![![1,0],![2,0]]
private def split := RawLabel.label sites 2
private def joined := RawLabel.label (fun _ : Fin 2 => sites 0) 2

-- Both arrays have coefficients (1,0,0,1). The diagonal below fixes both.
-- Its support {00,11} is not Cartesian at two distinct sites.
private def diag (x : RawCode) : Slice.Matrix x x :=
  fun z => if z.1 = z.2 then x.coeff z.1 else 0

#guard decide (∀ j, split.coeff j = ∑ i, split.coeff i * diag split (i,j))
#guard !(Slice.check split split (diag split) 2)
#guard Slice.check joined joined (diag joined) 2
#guard (Slice.extract joined joined (diag joined)).m == 1

-- The product of these local identities is c times the identity.
-- It fixes the array for c = 3 in characteristic two only.
private def scaledId (K : Type) [Field K] (c : K) :
    Kernel Grid (Fin split.n) (Fin split.n) K :=
  ⟨2,sites,fun j z => if split.color j z.1 = split.color j z.2 then 1 else 0,c⟩
private def reduced := Room.Diagonal.labelColumn 2 sites 2

#guard (Computation.checked 2 (.matrix split split (scaledId ℚ 1).entry)).isSome
#guard (Computation.checked 2 (.matrix split split (scaledId ℚ 3).entry)).isNone
#guard Room.correct reduced reduced (scaledId (ZMod 2) 3)
#guard !(Room.correct reduced reduced (scaledId (ZMod 2) 2))

end Verification.SliceExamples

namespace Verification.PairExamples
open Certified Certified.Watch Certified.RationalRead
open ExactPrice.Residue ExactPrice.Residue.Room ExactPrice.Residue.Room.Length

private def unit (x : Grid) (j : Fin 2) : PrimeTable 2 :=
  column (RawLabel.label ![x] 2) (fun i : Fin 2 => if i = j then 1 else 0)
    (by
      intro h
      have e : (if j = j then (1 : ZMod 2) else 0) = 0 := congrFun h j
      simp at e)
private def a := unit ![0,0] 0
private def b := unit ![0,0] 1
private def c := unit ![1,0] 1

-- The order in each branch is sum, summand, common binary label.
private def coeffs (z : PrimeTable 2) := (List.finRange z.code.n).map fun i => (z.entries i).val
#guard (combine a b).vars.map coeffs ==
  [[1,1],[1,0],[1,1], [1,1],[0,1],[1,1]]
#guard (combine a a).vars.isEmpty   -- the sum is zero in characteristic two
#guard (combine a c).vars.isEmpty   -- the given sites differ
#guard (multiply a c).vars.length == 6
#guard (edgePrice 2 ![![0,0],![3,4]] 7).vars.map (·.code.n) == [9,9]

end Verification.PairExamples
