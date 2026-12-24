import RH.Digits.Parameters.BinaryComputeInput
import RH.Primes.Tests.BinaryEndInteger
import Lean.Compiler.IR

/-! Inspect the actual compiled routine before any tests on large inputs.
The short path must contain no call to checkLong, C, b, X, or a power. -/
open Lean
namespace Disk.Binary

set_option maxHeartbeats 500000 in
run_cmd do
  let env ← getEnv
  let some d := IR.findEnvDecl env ``checkScale | throwError "missing checkScale IR"
  logInfo m!"{d}"
  let .fdecl _ #[j,t] _ body info := d | throwError "checkScale must take only J,t"
  if info.sorryDep?.isSome then throwError "invalid dependency"
  let .vdecl a _ (.lit (.num 2)) b := body | throwError "expected literal 2"
  let .vdecl q _ (.fap mul args) b := b | throwError "expected multiplication"
  unless mul == ``Nat.mul && args == #[.var a,.var t.x] do throwError "expected 2t"
  let .vdecl k _ (.fap named #[]) b := b | throwError "expected a closed cap"
  let some capIR := IR.findEnvDecl env named | throwError "missing cap IR"
  logInfo m!"{capIR}"
  let .fdecl _ #[] _ (.vdecl x _ (.lit (.num cap)) (.ret (.var answer))) capInfo := capIR
    | throwError "the cap must be a literal, without any call"
  unless x == answer && cap == C₀ && cap == 2^152 && !capInfo.sorryDep?.isSome do
    throwError "expected the fixed cutoff"
  let .vdecl c _ (.fap lt ys) (.dec drop _ _ _ (.case _ cond _ alts)) := b
    | throwError "expected comparison and immediate branch"
  unless lt == ``Nat.decLt && ys == #[.var q,.var k] && drop == q && cond == c do
    throwError "expected the strict test 2t < C₀"
  let #[.ctor no slow,.ctor yes fast] := alts | throwError "missing branch"
  unless no.name == ``Bool.false && yes.name == ``Bool.true do throwError "wrong branches"
  let .dec _ _ _ _ (.dec _ _ _ _ (.ret (.var result))) := fast
    | throwError "short branch may only release arguments and return"
  unless result == c do throwError "short branch must return true"
  let .vdecl v _ (.fap long zs) (.ret (.var answer)) := slow
    | throwError "long branch must call the original comparison"
  unless long == ``checkLong && zs == #[.var j.x,.var t.x] && v == answer do
    throwError "long branch must return checkLong J t"
  logInfo "Short branch verified. Its only arithmetic calls are Nat.mul and Nat.decLt."

end Disk.Binary

/-! The input at the original lower bound, then the last exponent for
which a strict short-window test can return immediately. The equality
case is checked symbolically without running the exhaustive branch. -/
open UniformDigits.OneParameters
namespace Disk.Binary

#guard threshold 100000 == 272
#guard checkScale 100000 (threshold 100000)
#guard checkScale 100000 (2^151 - 1)
#guard checkScale (2^128) (threshold (2^128))
#guard C₀ == 2^152
#guard !(decide (2 * (2^151) < C₀))

example (J t : ℕ) (small : 2*t < C₀) : checkScale J t = true := by
  rw [checkScale, ite_eq_left small]

example (J t : ℕ) (long : C₀ ≤ 2*t) : checkScale J t = checkLong J t := by
  rw [checkScale, ite_eq_right (not_lt.mpr long)]

example (J : ℕ) : checkScale J (2^151) = checkLong J (2^151) := by
  rw [checkScale,ite_eq_right (by decide)]

run_cmd Lean.logInfo "Checked the minimum scale, a very large J, the last strict acceptance, and equality."

end Disk.Binary
