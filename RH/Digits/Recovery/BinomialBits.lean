-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Digits.Recovery.BinomialRead
public import RH.Prices.Views.Basic

/-! Copies of the integer binomial values modulo two determine the destination labels. -/
@[expose] public noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
namespace UniformDigits.BinomialRead
variable {L S : Type}

/-- The same bit may be read at several intervals. -/
def column (z : L → ℤ) (j : ℕ) : L → ZMod 2 := fun l => digit (z l) j

private lemma lift_one (z : ℤ) (j : ℕ) :
    z % 2^(j+1) = z % 2^j + 2^j * (((digit z j : ZMod 2).val):ℤ) := by
  rw [digit_mod,ZMod.val_intCast,pow_succ,show ((2:ℕ):ℤ)=2 from rfl,Int.emod_emod]
  simp only [Int.emod_def,Int.ediv_ediv_of_nonneg (show (0:ℤ) ≤ 2^j by positivity)]
  ring

/-- The first m bits may already be present. Only the following d bits are asked for. -/
lemma assemble {V : View S L} {v : S} (z : L → ℤ) (m d : ℕ)
    (base : V.Has v (fun l => z l % 2^m))
    (rows : ∀ j : Fin d, V.Has v (column z (m+j.val))) :
    V.Has v (fun l => z l % 2^(m+d)) := by
  intro l t h
  induction d with
  | zero => exact base h
  | succ d ih =>
    have eq := rows ⟨d,lt_add_one _⟩ h
    change (digit (z l) (m+d) : ZMod 2) = digit (z t) (m+d) at eq
    specialize ih (fun j => rows j.castSucc)
    dsimp only at ih ⊢
    rw [←Nat.add_assoc,lift_one,lift_one,eq,ih]

lemma all_low {V : View S L} {v : S} (z : L → ℤ) (d : ℕ)
    (rows : ∀ j : Fin d, V.Has v (column z j.val)) :
    V.Has v (fun l => z l % 2^d) := by
  simpa only [zero_add] using assemble z 0 d (V:=V) (v:=v)
    (by intro _ _ _; simp) (by simpa only [zero_add] using rows)

end UniformDigits.BinomialRead
