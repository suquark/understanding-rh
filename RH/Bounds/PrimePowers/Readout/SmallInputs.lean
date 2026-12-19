module
public import RH.Bounds.PrimePowers.Readout.SmallRoom
public import RH.Digits.Recovery.Signals.LabelBook
import RH.Digits.Arithmetic.Basic

/-! Read the width bound directly from the signed integer digits.
The old analytic width hypothesis is needed only to prove the final size bound. -/
@[expose] public section
open NumberField Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.SmallBox
open DigitLabels
variable {L : Type} {n : ℕ} (l : Labels L)

def maximum (v : Fin n → L → ℤ) :=
  let a := (Labels.fin n).pair l
  letI := a.eq
  a.all.toFinset.sup fun t => (v t.1 t.2).natAbs

theorem maximum_iff (v : Fin n → L → ℤ) (u : ℕ) :
    maximum l v ≤ u ↔ ∀ i e, (v i e).natAbs ≤ u := by
  let a := (Labels.fin n).pair l
  let := a.eq
  rw [maximum,Finset.sup_le_iff]
  exact ⟨fun h i e => h (i,e) (List.mem_toFinset.mpr (a.cover _)),fun h t _ => h t.1 t.2⟩

variable (z : Fin n → L → 𝓞 ℚ)

def magnitude := maximum l (fun i e => (z i e).val.num)

def make (q m : ℕ) (hs : 5 ≤ m) := build q m (magnitude l z) (by omega)

theorem covers (q m : ℕ) (hs : 5 ≤ m) (i : Fin n) (e : L) :
    z i e ∈ (make l z q m hs).W := by
  apply (width (q:=q) (m:=m) (a:=magnitude l z) (by omega)).mpr
  exact (maximum_iff l (fun i e => (z i e).val.num) (magnitude l z)).mp le_rfl i e

theorem maximum_le (Q : DigitPrime ℚ) {m : ℕ}
    (hw : ∀ i e, WidthLE (z i e) (2*m*Q.c)) :
    magnitude l z ≤ Q.q^(2*m) := by
  apply (maximum_iff ..).mpr
  intro i e
  have h := (hw i e).abs_rat
  have ea : exp (2 * m * Q.c) = ((Q.q ^ (2*m):ℕ):ℝ) := by
    rw [Nat.cast_pow,DigitPrime.c,digitCost,Module.finrank_self,Nat.cast_one,div_one,
      ← exp_log (pow_pos (Nat.cast_pos.mpr Q.q_pos : (0:ℝ) < Q.q) (2*m)),log_pow]
    push_cast
    rfl
  rw [ea] at h
  have h' : |Rat.integerIndex (z i e)| ≤ ((Q.q^(2*m):ℕ):ℤ) := by exact_mod_cast h
  rw [abs_le] at h'
  change (Rat.integerIndex (z i e)).natAbs ≤ _
  omega

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.SmallBox
end
