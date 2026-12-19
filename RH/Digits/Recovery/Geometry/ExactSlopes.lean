module
public import RH.Digits.Recovery.Geometry.ExactFan
public import RH.Digits.Recovery.Geometry.ExactCorner
import all RH.Digits.Recovery.Lower.Extract

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open Resonance
@[expose] public def ends {n : ℕ} (b : ℚ) : Fan.Bin n → ℚ × ℚ
  | .mid j => (cut b n j.val,cut b n (j.val+1))
  | _ => (0,0)

variable {q : ℕ} {p : Params q} {b : ℚ}

theorem slopes (e : (b:ℝ) = p.B) {i : p.Bin} (hi : i.reg) :
    ((ends b i).1:ℝ) = hi.clockSector.lo ∧ ((ends b i).2:ℝ) = hi.clockSector.hi := by
  change Fan.Bin p.count at i
  cases i with
  | mid j => exact ⟨cut_spec e j.castSucc,cut_spec e j.succ⟩
  | _ => exact ⟨Rat.cast_zero,Rat.cast_zero⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
