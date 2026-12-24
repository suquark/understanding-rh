import RH.Primes.Search.WideBase

/-! The search inspects M adjacent cells in each doubling interval.
It uses the unweighted product of primes in each half-open cell. -/
open Finset Disk.Binary Real
namespace RampWindow.Wide

def primeProduct (a b : ℕ) : ℕ := ∏ p ∈ block a b, p.val

def checkCell (n a b : ℕ) : Bool :=
  decide (b^((n-1)*b) ≤ a^((n-1)*b) * primeProduct a b ^ n)

def row (n W d : ℕ) : Bool :=
  (List.range W).all fun i => checkCell n (d*(W+i)) (d*(W+i+1))

def scan (n W d j : ℕ) : Bool :=
  (List.range j).all fun i => row n W (d*2^i)

def test (J t H : ℕ) : Bool :=
  scan (m J t) (M J t) (unit J t H) (depth J t)

theorem test_iff {J t H : ℕ} :
    test J t H = true ↔ ∀ i < depth J t, ∀ j < M J t,
      checkCell (m J t) (unit J t H * 2^i * (M J t+j))
        (unit J t H * 2^i * (M J t+j+1)) = true := by
  simp only [test,scan,row,List.all_eq_true,List.mem_range]

theorem checkCell_iff {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    checkCell n a b = true ↔
      keep n * (log b - log a) * b ≤ ∑ p ∈ block a b, log p.val := by
  have prod : 0 < (primeProduct a b:ℝ) := by
    exact Nat.cast_pos.mpr (prod_pos fun p _ => p.prop.pos)
  have hp : log (primeProduct a b) = ∑ p ∈ block a b, log p.val := by
    rw [primeProduct,Nat.cast_prod,log_prod fun p _ => Nat.cast_ne_zero.mpr p.prop.ne_zero]
  have ap := Nat.cast_pos (α:=ℝ) |>.mpr ha
  have bp := Nat.cast_pos (α:=ℝ) |>.mpr hb
  have np := Nat.cast_pos (α:=ℝ) |>.mpr hn
  rw [checkCell,decide_eq_true_eq,←Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_pow,←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,hp,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one,keep]
  field_simp
  constructor <;> intro h <;> linarith only [h]

end RampWindow.Wide
