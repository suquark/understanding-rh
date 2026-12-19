import RH.Supplement.Extension.PrefixRun
import RH.Supplement.PrimeOrder.OrderedClock
import RH.Supplement.PrimeOrder.OrderedQueue
import RH.Bounds.Levels.LevelProgram
import RH.Bounds.Levels.LevelLaunch

/-! Build the sampling degree from the ordinary row and the requested sector indices. -/
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitSum High Primes
open High.History ExactPrice.Offset
open ExactPrice.Temperatures
namespace ResidueGrowth.Ordinary.Request

variable {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) (idx : Grid.Cases j A)

local instance main : Fact (Nat.Prime 1000003) := ⟨by norm_num⟩

def history :=
  let m := length j A
  let core := (ExactBands.rows 1000003 m idx.val.2).2
  PageOrder.source 1000003 (base j A) m (Levels.second 1000003 m).val A core idx.val.1
    (Grid.ready hj ha idx)

def factor :=
  PageOrder.multiplier (history hj ha idx) 1000003 (base j A) (length j A) A
    (100*digitExponent+3) (copies j A)

variable (step floor : ℕ)

def sampleLevel :=
  max (pair hj ha idx step floor).1 (heat hj ha idx step * factor hj ha idx)

def entireBook :=
  let m := length j A
  let bands := ExactBands.rows 1000003 m idx.val.2
  PageOrder.produce (table j A).book bands.1 (history hj ha idx)
    (base j A) m j (100*digitExponent+3) A (sampleLevel hj ha idx step floor)

theorem actual_level :
    (entireBook hj ha idx step floor).level = sampleLevel hj ha idx step floor := rfl

theorem degree_floor : floor ≤ sampleLevel hj ha idx step floor :=
  le_max_of_le_left (minimal hj ha idx step floor).1

def indexCut {L X I : Type} (raw : SectorSchema.Raw L X I)
    (w : Σ _ : ℕ, Graded.Deg X I) :=
  letI := raw.rows.eq
  letI := raw.taps.eq
  SectorSchema.Scan.cut raw.rows.all raw.taps.all w

def batchFloor {L X I : Type} (raw : SectorSchema.Raw L X I)
    (ws : List (Σ _ : ℕ, Graded.Deg X I)) :=
  (ws.map (indexCut raw)).foldr max 0

theorem covers_degrees {L X I : Type} (raw : SectorSchema.Raw L X I)
    (ws : List (Σ _ : ℕ, Graded.Deg X I)) (w : Σ _ : ℕ, Graded.Deg X I) (hw : w ∈ ws) :
    indexCut raw w ≤ sampleLevel hj ha idx step (batchFloor raw ws) :=
  by
    refine le_trans ?_ (degree_floor hj ha idx step _)
    induction ws with
    | nil => cases hw
    | cons v vs ih =>
      change indexCut raw w ≤ max (indexCut raw v) (batchFloor raw vs)
      rcases List.mem_cons.mp hw with rfl | h
      · exact le_max_left ..
      exact le_max_of_le_right (ih h)

end ResidueGrowth.Ordinary.Request
