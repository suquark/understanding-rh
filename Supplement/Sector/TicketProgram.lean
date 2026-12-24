import Supplement.Sector.TicketCompiler
import Supplement.Sector.TicketRelabel
import Supplement.Sector.Observations
import Supplement.Sector.AmountShift

/- A finite list of ordinary sectors for the input table and the supplied
   rational grid. No geometric or arithmetic price is supplied to the program. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice Thermal.Witness Primes
open UniformDigits UniformDigits.BinaryCompute UniformDigits.Whole Disk.Binary
open TicketAmounts
namespace TicketInput.Program

variable (v : Params) (n : ℕ) (T : Restart.Table) (s : LayerScale)

def signal (i : BinaryAngles.Idx v n) (a : Assign v n) : ℤ :=
  (proj v n i.1 a).1.signal i.2

def original : RawCode :=
  let _ := End.encode v n
  central (observations v n)

abbrev Axis := TicketAmounts.Axis v n T (width v)

def sector : ℕ → (Axis v n T → ℕ) → (Axis v n T → ℕ) → RawCode × Amount :=
  let _ := End.encode v n
  issueSector (observations v n) (profile v n T s (width v))
    (coeff (values v n T (width v) (signal v n) (y v n)) (number v n T (width v)))

def pages : ℕ → List TicketLower.Entry :=
  let l := indices (Axis v n T)
  TicketLower.scan l l (fun N a d => TicketLower.keep (sector v n T s N a d))

def runAtScale := TicketLower.checkAt n (original v n)
  (basePrice v n T s (width v)) (pages v n T s)

def runAt (H : ℕ) := runAtScale v n T ⟨H,0⟩

local instance nf : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance pb : PrimeBase rationals := PrimeBase.of_equiv identify

open UniformDigits.BinomialRead
noncomputable section
variable {outer core : Band} (reg : RegularL v.b v.m v.q outer core)
    (ht : Restart.Prints T outer)

abbrev plan := End.Single.plan v n reg
abbrev powerIndex := Bin.Tap (plan v n reg) n (width v) s.H
abbrev rowIndex := Bin.Row (plan v n reg) n (width v) s.H

def powersEquiv : Axis v n T ≃ powerIndex v n s reg :=
  (rowEquiv v n T reg ht (width v)).trans (Bin.tapEquiv (plan v n reg) n (width v) s.H)
def rowsEquiv : Axis v n T ≃ rowIndex v n s reg :=
  (rowEquiv v n T reg ht (width v)).trans (Bin.rowEquiv (plan v n reg) n (width v) s.H)

abbrev printedMask := Rows.mask (plan v n reg) n (width v) s.H
abbrev printedValues : Rows.Index (plan v n reg) n (width v) → Assign v n → 𝓞 ℚ :=
  let p := plan v n reg
  letters (𝓞 ℚ) (Rows.signal p n (width v) (End.x v n) (y v n) ∘ Sigma.fst)
    (Rows.number p n (width v) ∘ Sigma.fst)

abbrev arrays := (table v n).maskBose (printedMask v n s reg) (printedValues v n reg)
abbrev array {F : Type} [Field F] (j : 𝓞 ℚ →+* F) :
    Graded F (Assign v n) (rowIndex v n s reg) (powerIndex v n s reg) :=
  ((arrays v n s reg).map j).graded (TicketAmounts.k v n T s (width v))

set_option maxHeartbeats 2000000 in
theorem compiled (N : ℕ) (d : Graded.Deg (rowIndex v n s reg) (powerIndex v n s reg)) :
    let B := array v n T s reg Lists.inclusion
    let out := sector v n T s N (d.2 ∘ powersEquiv v n T s reg ht) (d.1 ∘ rowsEquiv v n T s reg ht)
    RationalRead.seen identify out.1 = seen (B.sectorView N d) (B.sector N d) ∧
      out.2.val = B.score d := by
  classical
  let _ := End.encode v n
  let w := width v
  let p := plan v n reg
  exact issue_binomial identify Lists.inclusion (observations v n) (table v n)
    (observations_iff v n) p n w s.H (values v n T w (signal v n) (y v n))
    (TicketAmounts.number v n T w)
    (Rows.signal p n w (End.x v n) (y v n) ∘ Sigma.fst)
    (Rows.number p n w ∘ Sigma.fst) (rowEquiv v n T reg ht w)
    (values_eq v n T reg ht w (End.x v n) (y v n)) (number_eq v n T reg ht w)
    (TicketAmounts.k v n T s w) (profile v n T s w) (names v n T reg ht s w) N d

end

set_option maxHeartbeats 2000000 in
theorem succeeds (clear : Cleared v (OnePeriod.block v) T s.H (width v))
    (hp : 2^128 ≤ v.P) {outer core : Band}
    (reg : RegularL v.b v.m v.q outer core) (ht : Restart.Prints T outer) :
    ∀ᶠ m in atTop, runAtScale v (OnePeriod.block v) T s m = true := by
  classical
  let n := OnePeriod.block v
  let _ := End.encode v n
  let w := width v
  let e := powersEquiv v n T s reg ht
  let f := rowsEquiv v n T s reg ht
  let l := indices (Axis v n T)
  let enc := sector v n T s
  have all {I : Type} (g : Axis v n T ≃ I) (i : I) : i ∈ l.map g := by
    obtain ⟨j,rfl⟩ := g.surjective i
    exact List.mem_map_of_mem (listed j)
  have h := TicketLower.actual identify Lists.observations stock.1 stock.2 v hp reg
    s.H (TicketAmounts.k v n T s w) (positive v n T s w) (original v n) (basePrice v n T s w)
    (large v n T reg ht s w) (central_ok identify (observations_iff v n))
    (base_ok v n T reg ht s w clear)
    (l.map e) (l.map f) (fun N a d => enc N (a ∘ e) (d ∘ f)) (all e) (all f)
    (fun N _ D => compiled v n T s reg ht N D)
  have same := scan_equiv e f l l (fun N a d => TicketLower.keep (enc N a d))
  unfold runAtScale pages
  rw [← same]
  exact h

end TicketInput.Program
