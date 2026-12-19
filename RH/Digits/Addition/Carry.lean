module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Addition.Invariant
public import RH.Digits.Comparison.FrameExistence
import RH.Digits.Comparison.ApertureMass
import RH.Digits.Labels.CenteredPrice
import RH.Digits.Arithmetic.Box
import RH.Digits.Arithmetic.Residue
import RH.Tensor.Layout.Geometry

/-!
# The two free residues and the exact horizontal entry

At full precision choose the two oblique residues. Subtract their
representatives from the accumulator and send the resulting integer
at the horizontal point. Reduction of this integer recovers the
third residue, and summing all three integers recovers the accumulator.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {Q : DigitPrime ℚ}
variable {sa : ScaleParams} {s : Scale Q.q sa}

variable {D n : ℕ} {r : ReadFrame}
variable {E ι : Type}

noncomputable section

private abbrev Extended (Q : DigitPrime ℚ) (s : Scale Q.q sa) (E : Type) (n : ℕ) :=
  E × (Fin n → ZMod (Q.q^s.N)) × (Fin n → ZMod (Q.q^s.N))

/-- One horizontal integer has the width of a residue plus a bounded excess. -/
private abbrev Box (Q : DigitPrime ℚ) (N t : ℕ) :=
  WidthBox (N * Q.c + t + Q.C + 3)

variable {plan : Plan} {w : Fin n → E → 𝓞 ℚ}
variable (hw : ∀ i t, WidthLE (w i t) (accWidth Q plan s s.N))

private def horizontal (z : Extended Q s E n) (i : Fin n) : Box Q s.N plan.pad :=
  ⟨w i z.1 - (Q.rep s.N (z.2.1 i) + Q.rep s.N (z.2.2 i)), by
    have h := (Q.width_rep s.N (z.2.1 i)).add_same (Q.width_rep s.N (z.2.2 i))
    apply ((hw i z.1).sub h).mono
    rw [accWidth, credit_end]
    have h₂ := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    rw [← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith only [h₂,Q.C_pos,Nat.cast_nonneg (α:=ℝ) plan.pad]⟩

private def pieces (i : Fin n) : Fin 3 → Extended Q s E n → 𝓞 ℚ :=
  ![fun z => (horizontal hw z i).val,fun z => Q.rep s.N (z.2.1 i),
    fun z => Q.rep s.N (z.2.2 i)]

private lemma exact_accumulator (i : Fin n) :
    w i ∘ Prod.fst = ∑ j, pieces hw i j := by
  funext z
  rw [Fin.sum_univ_three]
  change w i z.1 = (_ - (_ + _)) + Q.rep s.N (z.2.1 i) + Q.rep s.N (z.2.2 i)
  rw [add_assoc,sub_add_cancel]

private lemma horizontal_red (z z' : Extended Q s E n)
    (h : horizontal hw z = horizontal hw z') :
    residue Q s.N w z.1 - z.2.1 - z.2.2 = residue Q s.N w z'.1 - z'.2.1 - z'.2.2 := by
  have back (u : Extended Q s E n) (i : Fin n) :
      Q.red s.N (horizontal hw u i).val = (residue Q s.N w u.1 - u.2.1 - u.2.2) i := by
    change Q.red s.N (w i u.1 - (_ + _)) = _
    rw [map_sub,map_add,Q.red_rep,Q.red_rep,← sub_sub]
    rfl
  funext i
  rw [← back z, ← back z', h]

/-- The same estimate pays both the initial width and the carry.
Since (3/2)^33 ≤ 10^6, it suffices that log (3/2) ≥ 1/3. -/
public lemma log_eleven {q : ℕ} (h : 10^6 ≤ q) : 11 ≤ log q := by
  have l := log_le_log (by positivity : (0:ℝ) < (3/2:ℝ)^33)
    ((show (3/2:ℝ)^33 ≤ 10^6 by norm_num).trans (by exact_mod_cast h : (10:ℝ)^6 ≤ q))
  rw [log_pow] at l
  norm_num at l
  linarith only [l,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3/2)]

public lemma log_eight {q : ℕ} (h : 10^6 ≤ q) : 8 ≤ log q :=
  (by norm_num : (8:ℝ) ≤ 11).trans (log_eleven h)

/-- Each group of 1,250 extra digits pays one unit of ordinary cost,
since a digit contributes at least (log q)/10,000. At log q ≥ 9 the
eight fixed groups also leave one unit for the finite width errors. -/
@[expose] public def extraFor (d t u A : ℕ) : ℕ :=
  10000 * (u + 3) + 1250 * (8 + d * (t + 2 * A + 6))

private lemma finite_margin (Q : DigitPrime ℚ) (large : 10^6 ≤ Q.q) (t u : ℕ) {A : ℕ}
    (hA : Q.C ≤ A) (s : Scale Q.q sa) :
    u * log Q.q + 1 ≤ quota Q ⟨t, extraFor (Module.finrank ℚ ℚ) t u A⟩ s s.N -
      s.N * log Q.q * (ReadFrame.atDepth s.N).F.mass -
      (log (Nat.card (Box Q s.N t)) - s.N * log Q.q) := by
  have hq := log_q_pos Q
  have hv : log Q.q / 10000 ≤ apertureMass * log Q.q / 100 := by
    linarith only [mul_le_mul_of_nonneg_right apertureMass_lower hq.le]
  have hw : (t:ℝ) + Q.C + 3 + log 3 ≤ (t:ℝ) + 2 * A + 6 := by
    linarith only [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num),
      hA, Nat.cast_nonneg (α := ℝ) A]
  have hs : u * log Q.q + 1 + 2 * penalty Q + log Q.q +
      Module.finrank ℚ ℚ * ((t:ℝ) + Q.C + 3 + log 3) ≤
      (extraFor (Module.finrank ℚ ℚ) t u A : ℝ) * (apertureMass * log Q.q / 100) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
    have hn : 0 ≤ (Module.finrank ℚ ℚ:ℝ) * ((t:ℝ) + 2 * A + 6) := by positivity
    have hlog := mul_le_mul_of_nonneg_left (log_eleven large) (by
      positivity : 0 ≤ (8:ℝ) + Module.finrank ℚ ℚ * ((t:ℝ) + 2 * A + 6))
    unfold extraFor penalty
    push_cast
    linarith only [hlog, hn, mul_le_mul_of_nonneg_left hw
      (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ ℚ))]
  have hN : (0 : ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  have h := (ReadFrame.calibrated hN).2
  rw [← sub_le_iff_le_add', le_div_iff₀ hN] at h
  have hcard : log (Nat.card (Box Q s.N t)) - s.N * log Q.q ≤
      Module.finrank ℚ ℚ * ((t:ℝ) + Q.C + 3 + log 3) := by
    have hq := Q.c_pos
    have hc := Q.C_pos
    have he : Q.c = log Q.q := by simp [DigitPrime.c,digitCost]
    have hb := log_card_widthBox_le (by positivity :
        0 ≤ (s.N:ℝ) * Q.c + t + Q.C + 3)
    rw [Module.finrank_self,Nat.cast_one,one_mul,← he]
    unfold Box
    linarith only [hb]
  simp only [quota, credit_end]
  linear_combination hs + log Q.q * h + hcard

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
