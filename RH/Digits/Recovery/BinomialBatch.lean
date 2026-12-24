module
public import RH.Digits.Recovery.BinomialTail
public import RH.Digits.Recovery.BinomialMask
import Mathlib.Tactic.FieldSimp

/-! One extra tap serves every bit of an output. Its charge above the
reference is at most b/σ, independently of the number of bits. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Bose Bose.Paper Panel Activation Thermal.Witness
open scoped Classical RealInnerProductSpace

namespace UniformDigits.BinomialRead

variable {L : Type} (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    {n : ℕ} (out : Fin n → S.I) (b : ℝ)

/-- One shared centre tap per output. The high-bit rows are not
among these taps, irrespective of how many are requested. -/
abbrev boosted :=
  (original V S).masks (fun _ : Fin n => centre b) (fun j => varAt S (out j))

section
variable [Finite L]

theorem use_aux (j : S.I) (a : (S.tent j).I) (z : L → ℤ) (k : ℕ)
    (eq : S.z j = fun l => (z l : 𝓞 ℚ))
    (loc : V.center.Holds (S.tent j).row.pair.site z)
    (hb : 0 ≤ (S.tent j).row.b) (M : Mask)
    (fit : FitsWire M (scaled ((S.tent j).head a).pair k) (S.tent j).row.pair) :
    Translation (boosted V S out b) M (intSig (fun l => Ring.choose (z l) k)) := by
  have orig := of_sensor V S j a z k eq loc hb M fit
  have r := orig.rename ((original V S).embeds_masks (fun _ : Fin n => centre b)
    (fun j => varAt S (out j)))
  rw [intSig,Signal.rename_C] at r
  exact r

theorem use_output (j : Fin n) (a : (S.tent (out j)).I) (z : L → ℤ) (k : ℕ)
    (eq : S.z (out j) = fun l => (z l : 𝓞 ℚ))
    (hb : 0 ≤ b) (M : Mask)
    (fit : FitsWire M (scaled ((S.tent (out j)).head a).pair k) ⟨0,b⟩) :
    Translation (boosted V S out b) M (intSig (fun l => Ring.choose (z l) k)) := by
  have h := (from_sensor V S (out j) a z eq).1
  have head := ((original V S).embeds_masks (fun _ : Fin n => centre b)
    (fun j => varAt S (out j))).taps h
  rw [map_sub,intSig,Signal.rename_C,sub_eq_add_neg] at head
  have tail := centre_tap (U:=original V S) b (fun j => varAt S (out j)) j
  exact read_mask z k head tail.neg (.actual (fun _ _ e => congrArg z (e.2 rfl)))
    ((S.tent (out j)).head_neg a).le hb M fit

end
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
    {α : Type} [Fintype α] (M : α → Mask) (z : α → L → ℤ) (j : α → ℕ)

omit [Fintype α] in
lemma letter (l : α) :
    lift (letters (𝓞 ℚ) z j) l = fun e => ((digit (z l e) (j l)):ℚ) :=
  funext fun _ => map_intCast (algebraMap (𝓞 ℚ) ℚ) _

theorem paid [Fintype L] {σ t : ℝ} (ht : 0 < t) (hs : 0 < σ)
    (y : Fin n → L → ℤ) (a : ∀ l, (S.tent (out l)).I)
    (sig : ∀ l, S.z (out l) = fun x => (y l x : 𝓞 ℚ))
    (fac : ∀ l, 0 ≤ (S.tent (out l)).head (a l) σ)
    (high : ∀ l, σ/64 < (S.tent (out l)).row σ)
    (reads : ∀ l, Translation (boosted V S out (σ/64)) (M l)
      (intSig (fun e => digit (z l e) (j l)))) :
    Costs (plus Z) (rate (ints i) V M (letters (𝓞 ℚ) z j) t)
      (point i V S t) ((n:ℝ)/64) := by
  let A := fun l => (S.tent (out l)).head (a l)
  let B := fun l => (S.tent (out l)).row
  refine cost_with Z i ht V S M (letters (𝓞 ℚ) z j)
    (fun _ : Fin n => centre (σ/64)) (fun l => varAt S (out l))
    (fun l => witness (A l) (B l)) ?_ ?_ ?_ ?_
  · intro l
    obtain ⟨h,r⟩ := from_sensor V S (out l) (a l) (y l) (sig l)
    exact old_read h r
  · intro l
    exact gap hs (high l) (S.tent (out l)).row_neg.le
  · calc
      _ ≤ ∑ _ : Fin n, (σ/64)/σ := Finset.sum_le_sum fun l _ =>
        toll ht hs (by positivity) ((S.tent (out l)).head_pos _).le
          (S.tent (out l)).row_neg.le (fac l) (high l).le
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
  · intro l
    rw [letter]
    exact reads l

end UniformDigits.BinomialRead
end
