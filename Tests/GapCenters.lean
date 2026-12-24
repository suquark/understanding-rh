import RH.Bounds.PrimePowers.Sensors.WideKernel
import RH.Primes.Search.WideBand
import Lean.Compiler.IR

/-! Independent audit. A rational table printing the initial band
already suffices to print the smaller interval of every tent.
The endpoint calculation does not use a choice of mesh. -/

open Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Restart (Prints Table liftPair)
open Disk.Binary.Sensor
open scoped Classical
namespace TentTable

def midpoint (d : ℚ × ℚ) : ℚ := (d.1+d.2)/2
def radius (d : ℚ × ℚ) : ℚ := (d.2-d.1)/8
def kernel (d : ℚ × ℚ) : ℚ × ℚ :=
  (midpoint d-radius d/16,midpoint d+radius d/16)
def smallTable (T : Table) : Table := T.image kernel

theorem table_exact {T : Table} {B : Band} (h : Prints T B) :
    Prints (smallTable T) (keptBand B) := by
  let I (a : Piece B) := (center a*(1-β a/16), center a*(1+β a/16))
  have key (a : Piece B) (d : ℚ × ℚ) (eq : liftPair d = a.val) :
      liftPair (kernel d) = I a := by
    have e : center a = (midpoint d:ℝ) := by
      rw [center,← eq]
      simp [liftPair,midpoint]
    have g : center a * β a = (radius d:ℝ) := by
      rw [center_beta,← eq]
      simp [liftPair,radius]
    apply Prod.ext <;> simp only [liftPair,kernel,Rat.cast_sub,Rat.cast_add,
      Rat.cast_div,Rat.cast_ofNat,I] <;> linarith only [e,g]
  change univ.image I = (T.image kernel).image liftPair
  ext z
  constructor
  · intro hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    have hit : a.val ∈ T.image liftPair := by rw [← h]; exact a.property
    obtain ⟨d,hd,eq⟩ := mem_image.mp hit
    exact mem_image.mpr ⟨_,mem_image_of_mem _ hd,key a d eq⟩
  · intro hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    let a : Piece B := ⟨liftPair d,by rw [h]; exact mem_image_of_mem _ hd⟩
    exact mem_image.mpr ⟨a,mem_univ _,(key a d rfl).symm⟩

theorem number_preserved (T : Table) : (smallTable T).card = T.card := by
  have one : Function.Injective kernel := by
    intro d e h
    have l := congrArg Prod.fst h
    have r := congrArg Prod.snd h
    simp only [kernel,midpoint,radius] at l r
    exact Prod.ext (by linarith only [l,r]) (by linarith only [l,r])
  exact card_image_of_injective _ one

-- These are the three adjacent records from the small dilation test
-- after division by X = 2. In particular a shared endpoint survives
-- as two separate rows.
def sample : Table := {(1/3,1/2),(1/2,5/7),(5/7,1)}
#guard smallTable sample == {(319/768,321/768),(1085/1792,1091/1792),(383/448,385/448)}
#guard (smallTable sample).card == 3
#guard smallTable ∅ == ∅
#guard midpoint (1/3,1/2) == 5/12 && radius (1/3,1/2) == 1/48
#guard let t := (1:ℚ)/16^5
       kernel (1,1+t) == (1+t*63/128,1+t*65/128)
#print axioms table_exact
#print axioms number_preserved

theorem print_kernel {J t : ℕ} (e : Fin (Disk.Binary.C J t) → ℤ) :
    Prints (smallTable (RampWindow.Wide.gapTable e))
      (keptBand (RampWindow.Wide.gapBand e)) :=
  table_exact (RampWindow.Wide.gap_print e)

def readPair (d : ℚ × ℚ) : ℚ × ℚ :=
  (midpoint d-radius d/12,midpoint d+radius d/12)

def fullPair (d : ℚ × ℚ) : ℚ × ℚ :=
  (midpoint d-radius d,midpoint d+radius d)

theorem all_pairs {B : Band} (a : Piece B) (d : ℚ × ℚ) (eq : liftPair d = a.val) :
    liftPair (fullPair d) = (lo a,hi a) ∧
    liftPair (readPair d) = (keepL a,keepR a) ∧
    liftPair (kernel d) = (center a*(1-β a/16),center a*(1+β a/16)) := by
  have e : center a = (midpoint d:ℝ) := by rw [center,← eq]; simp [liftPair,midpoint]
  have g : center a * β a = (radius d:ℝ) := by rw [center_beta,← eq]; simp [liftPair,radius]
  refine ⟨?_,?_,?_⟩ <;> apply Prod.ext <;>
    simp only [liftPair,kernel,fullPair,readPair,lo,hi,keepL,keepR,Rat.cast_sub,Rat.cast_add,
      Rat.cast_div,Rat.cast_ofNat] <;> linarith only [e,g]

-- For [1,129], the full, read and retained radii are 16, 4/3 and 1.
#guard fullPair (1,129) == (49,81)
#guard readPair (1,129) == (191/3,199/3)
#guard kernel (1,129) == (64,66)
#guard kernel (1,129) != readPair (1,129)
#guard smallTable {(1,129),(129,257)} == {(64,66),(192,194)}
#guard smallTable {(1,129),(129,257)} != smallTable {(1,257)}

#print axioms all_pairs
#print axioms print_kernel
#print axioms RampWindow.Wide.gap_print

open Lean
set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let allowed ← IO.FS.lines "inventory/externals.tsv"
  unless allowed[0]? == some "name" do throwError "bad external inventory"
  let roots := [``midpoint,``radius,``fullPair,``readPair,``kernel,``smallTable]
  let mut union : NameSet := {}
  let mut used : NameSet := {}
  for root in roots do
    let some decl := IR.findEnvDecl env root | throwError "missing {root}"
    unless decl.params.size == 1 && decl.params[0]?.any (·.ty != .erased) do
      throwError "unexpected table argument {root}"
    let mut todo := #[root]
    let mut seen : NameSet := {}
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      union := union.insert n
      let some d := IR.findEnvDecl env n | throwError "no IR for {n}"
      if d.getInfo.sorryDep?.isSome then throwError "invalid dependency {n}"
      if [`Classical,`Real,`RampWindow,`Disk.Binary].any (·.isPrefixOf n) then
        throwError "unexpected dependency on a scan, shift or non-rational object in {n}"
      match d with
      | .extern .. =>
        unless allowed.contains n.toString do throwError "unlisted external {n}"
        used := used.insert n
      | _ => _root_.Pure.pure ()
      for dep in IR.collectUsedDecls env [d] do
        unless seen.contains dep do todo := todo.push dep
    if root == ``smallTable then
      for n in [``kernel,``midpoint,``radius] do
        unless seen.contains n do throwError "missing call to {n}"
  logInfo m!"Independent tent tables. {roots.length} roots reach {union.size} IR declarations including {used.size} listed externals."
end TentTable
