import RH.Digits.Multiplicity.WeightTagRows
import RH.Digits.Rows.WeightCore

/-! The n-th subtotal uses rows n-k for k<h. Its coefficient
factor(x,n) A^k is one local function of the two first-input labels.
Only n=r, k=0 uses C r, and that coefficient is constant. -/
namespace UniformDigits.Weight.Tag
open Finset
open BinomialRow (mix part)
open OneTag (Frame Letters Target)
open TagStep (Rules)

variable {R P Ω : Type*} [CommRing R] [AddCommMonoid P]
variable {m h r n : ℕ} {d : Rules R P Ω m} {g : Ω → Frame P m r}
variable {L A lo hi x : R} {S C : ℕ → R} {q : Ω → P}

theorem factor_end (hm : 0 < m) (hr : r = OnePolynomial.r m h) :
    factor m h x r = -1 := by
  unfold factor
  split
  · subst h
    rw [hr, OnePolynomial.r_self hm,
      show 4*m-3 = 2*(2*m-2)+1 by omega, pow_succ, pow_mul]
    norm_num
  · rfl

theorem Held.weighted (w : Held d g L C) (s : Letters d g lo hi)
    (split : L = lo + hi) (tgt : Target g q)
    (step : ∀ n k, d.F (factor m h x n * A^k) 0 (fun t => (g t).Step))
    (hr : r = OnePolynomial.r m h) (room : m+h ≤ n+1) (hn : n ≤ r) :
    d.F (factor m h x n * part A h C n) m (fun t p => p ≠ q t) := by
  rw [part, mul_sum]
  refine Rules.sum le_rfl ?_
  intro k hk
  have size : m ≤ n-k := by omega
  rw [mul_assoc, mul_left_comm, ← mul_assoc (factor m h x n)]
  refine Rules.nat_mul le_rfl ?_ _
  rcases lt_or_eq_of_le ((Nat.sub_le n k).trans hn) with early|last
  · exact w.times_local s split tgt (step n k) size early
  · have hp := s.pos
    have he : n = r := by omega
    rw [last, show k = 0 by omega, pow_zero, mul_one, factor_end hp (he.trans hr), neg_one_mul]
    exact d.neg (w.at_target s split tgt (by omega) le_rfl)

/-- The contribution of each first piece is read on the original side
of its line. The subtotal uses C (n-k) for 0 ≤ k < h. -/
theorem Held.core_gain (w : Held d g L C) (s : Letters d g lo hi)
    (split : L = lo + hi) (tgt : Target g q)
    (step : ∀ n k, d.F (factor m h x n * A^k) 0 (fun t => (g t).Step)) (Γ : ℤ)
    (hh : h ∣ m) (hr : r = OnePolynomial.r m h)
    (rows : ∀ n ≤ r, mix L C n = S n) :
    d.F (core m h (Γ : R) x A S C) m (fun t p => p ≠ q t) := by
  rw [core, ← hr]
  refine Rules.sum_mem le_rfl ?_
  intro n hn
  obtain ⟨hk, hr'⟩ := mem_Ico.mp hn
  have nr := Nat.le_of_lt_succ hr'
  have room := OneTag.order_room s.pos hh hk
  have last := w.weighted s split tgt step hr room nr
  rw [← Int.cast_pow, ← Int.cast_mul]
  refine Rules.int_mul le_rfl (d.add ?_ last) _
  rw [← rows n nr]
  refine d.weak (d.ordinary le_rfl (w.low n nr)) ?_
  rintro t _ hu rfl
  have hp := Nat.pos_of_dvd_of_pos hh s.pos
  obtain ⟨hb, hab, _⟩ := tgt t n (by omega) nr
  exact (g t).opp hab (hu ((g t).base hb))

end UniformDigits.Weight.Tag
