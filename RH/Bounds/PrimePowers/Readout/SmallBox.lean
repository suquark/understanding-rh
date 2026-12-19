module
public import RH.Bounds.PrimePowers.Readout.DigitInterval
import Mathlib.Tactic.Linarith

/-! Build the decoder from the actual largest digit. The shared alphabet only
needs one more point than the total interpolation degree. -/
@[expose] public section
open NumberField Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

namespace SmallBox

def countC (m a : ℕ) := 2*(m*m)*a + 1
def radius (m a : ℕ) := countC m a * a
def countZ (q m a : ℕ) := 2*radius m a / (q-1) + 1

def build (q m a : ℕ) (hm : 0 < m) : Box (𝓞 ℚ) := by
  let c := countC m a
  let r := radius m a
  let n := countZ q m a
  let W := DigitInterval.table (-a) (a+1)
  let C := DigitInterval.table 1 (c+1)
  let Z := DigitInterval.table 0 n
  let Y := DigitInterval.table (-r) (n+r)
  have hn : 0 < n := Nat.succ_pos _
  have hw : W.card = 2*a+1 := by dsimp [W]; rw [DigitInterval.card]; omega
  have hc : C.card = c := by dsimp [C]; rw [DigitInterval.card]; omega
  have hz : Z.card = n := by dsimp [Z]; rw [DigitInterval.card]; omega
  have enough : m*m*(W.card-1) < C.card := by
    rw [hw,hc,Nat.add_sub_cancel,←mul_assoc,mul_comm (m*m) 2]
    exact Nat.lt_succ_self _
  refine ⟨m*m,W,C,Z,Y,Nat.mul_pos hm hm,
    Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega),
    by simp [C,DigitInterval.mem],enough,?_⟩
  intro z u w
  obtain ⟨zl,zu⟩ := DigitInterval.mem.mp z.property
  obtain ⟨ul,uu⟩ := DigitInterval.mem.mp u.property
  obtain ⟨wl,wu⟩ := DigitInterval.mem.mp w.property
  rw [DigitInterval.mem,map_add,map_mul]
  have hu := mul_le_mul_of_nonneg_right
    (show Rat.integerIndex u ≤ c by omega) (Nat.cast_nonneg a : (0:ℤ) ≤ a)
  have pos : 0 ≤ Rat.integerIndex u := by omega
  have prod : (c:ℤ)*a = r := (Nat.cast_mul c a).symm
  constructor
  · linarith only [zl,prod,hu,mul_le_mul_of_nonneg_left wl pos]
  · linarith only [zu,prod,hu,mul_le_mul_of_nonneg_left
      (show Rat.integerIndex w ≤ a by omega) pos]

theorem sizes (q m a : ℕ) (hm : 0 < m) :
    let b := build q m a hm
    b.W.card = 2*a+1 ∧ b.C.card = countC m a ∧ b.Z.card = countZ q m a ∧
      b.Z'.card = countZ q m a + 2*radius m a := by
  intro b
  refine ⟨?_,?_,?_,?_⟩
  · change (DigitInterval.table (-a) (a+1)).card = _
    rw [DigitInterval.card]
    omega
  · change (DigitInterval.table 1 (countC m a + 1)).card = _
    rw [DigitInterval.card]
    omega
  · change (DigitInterval.table 0 (countZ q m a)).card = _
    rw [DigitInterval.card]
    omega
  · change (DigitInterval.table (-radius m a) (countZ q m a + radius m a)).card = _
    rw [DigitInterval.card]
    omega

end SmallBox
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
