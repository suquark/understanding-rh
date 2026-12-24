import RH.Digits.Rows.BinomialRow
import RH.Digits.Multiplicity.OneTag

/-! In a scalar row n the number of available factors is n. The last
row has no independent second piece, so only its first-side estimate
is used at the target. -/
namespace UniformDigits.Weight.Tag
open Finset
open BinomialRow (mix source)
open OneTag (Frame Letters Marked Under Target)
open TagStep (Rules)

variable {R P Ω : Type*} [CommRing R] [AddCommMonoid P]
variable {m r n : ℕ} {d : Rules R P Ω m} {g : Ω → Frame P m r}
variable {L lo hi x : R} {C : ℕ → R}

structure Held (d : Rules R P Ω m) (g : Ω → Frame P m r)
    (L : R) (C : ℕ → R) : Prop where
  high : ∀ n < r, d.F (C n) 0
    (fun t p => (g t).Far p → n = 0 ∧ (g t).Right p ∨ (g t).Above n p)
  low : ∀ n ≤ r, d.F (mix L C n) 0 (Under g n)

private theorem low_pow (s : Letters d g lo hi)
    (hx : d.F x 0 (Under g n)) (k : ℕ) (hn : n+k ≤ r) :
    d.F ((-lo)^k * x) 0 (fun t p => (g t).B (n+k) p → (g t).Below (n+k) p) := by
  have prod (j : ℕ) : d.F ((-lo)^j * x) 0 (fun t p =>
      ∃ u v, u+v=p ∧ Under g n t u ∧ OneTag.LowSum (g t).Low j v) := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul]
      exact d.weak hx fun _ p h => ⟨p,0,add_zero _,h,.zero⟩
    | succ j ih =>
      rw [pow_succ',mul_assoc,neg_mul,mul_comm lo]
      refine d.neg (d.coarse ih s.low ?_)
      rintro t _ w ⟨u,v,rfl,h,hv⟩ hw
      exact ⟨u,v+w,(add_assoc ..).symm,h,.add hv hw⟩
  refine d.weak (prod k) ?_
  rintro t _ ⟨u,v,rfl,h,hv⟩ hb
  obtain ⟨far,go⟩ := (g t).low hn hb hv
  exact go (h far)

/-- Subtract the low part of L from the translation of every row. -/
theorem Held.remove (w : Held d g L C) (s : Letters d g lo hi)
    (split : L = lo + hi) (hn : n ≤ r) :
    d.F (mix hi C n) 0 (fun t p => (g t).B n p → (g t).Below n p) := by
  rw [show mix hi C = mix (-lo) (mix L C) by
    rw [BinomialRow.mix_mix,split,neg_add_cancel_left]]
  unfold mix
  refine Rules.sum (Nat.zero_le _) ?_
  intro j hj
  rw [mul_assoc]
  refine Rules.nat_mul (Nat.zero_le _) ?_ _
  have hj' := Nat.le_of_lt_succ hj
  have b := low_pow s (w.low j (hj'.trans hn)) (n-j) (by omega)
  rwa [Nat.add_sub_of_le hj'] at b

private theorem high_pow {a : ℕ} (s : Letters d g lo hi)
    (hx : Marked d g a x) (k : ℕ) :
    Marked d g (a+k) (hi^k * x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact ih.increment s

/-- Every term with earlier row i gains n-i further factors of hi. -/
theorem Held.residual (w : Held d g L C) (s : Letters d g lo hi)
    (split : L = lo + hi) (hn : n ≤ r) (hk : 0 < min m n)
    (prior : ∀ i < n, Marked d g i (C i)) :
    d.F (C n) (min m n) (fun t p => (g t).B n p → (g t).Below n p) := by
  have all := d.ordinary (min_le_left m n) (w.remove s split hn)
  rw [BinomialRow.mix_eq] at all
  have y : d.F (source hi C n) (min m n) (fun t p => ¬ (g t).B n p) := by
    unfold source
    refine Rules.sum (min_le_left ..) ?_
    intro i hi'
    rw [mul_assoc]
    refine Rules.nat_mul (min_le_left ..) ?_ _
    have b := high_pow s (prior i hi') (n-i)
    rw [Nat.add_sub_of_le hi'.le] at b
    exact b.gain hk
  have result := d.add (d.neg (d.weak y fun _ _ hu hb => (hu hb).elim)) all
  rwa [neg_add_cancel_left] at result

theorem Held.mark (w : Held d g L C) (s : Letters d g lo hi)
    (split : L = lo + hi) (hn : n < r) :
    Marked d g n (C n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have high := w.high n hn
    refine ⟨d.weak high (fun t _ hu hb => (g t).c_reserve
      hn hb (hu ((g t).base hb))), ?_⟩
    intro hk
    have low := w.residual s split hn.le hk (fun j hj => ih j hj (hj.trans hn))
    have np : n ≠ 0 := by omega
    exact d.meet (d.ordinary (min_le_left m n) high) low fun t _ up down hb =>
      (g t).opp ((up ((g t).base hb)).resolve_left (fun z => np z.1)) (down hb)

variable {q : Ω → P}

theorem Held.at_target (w : Held d g L C) (s : Letters d g lo hi)
    (split : L = lo + hi) (tgt : Target g q) (room : m ≤ n) (hn : n ≤ r) :
    d.F (C n) m (fun t p => p ≠ q t) := by
  have b := w.residual s split hn (lt_min s.pos (s.pos.trans_le room))
    (fun j hj => w.mark s split (hj.trans_le hn))
  rw [min_eq_left room] at b
  refine d.weak b ?_
  rintro t _ hu rfl
  have hq := tgt t n room hn
  exact (g t).opp hq.2.1 (hu hq.1)

/-- A coefficient formed by any one local function of x and A
takes only one step. Such a shift is needed only for n < r. -/
theorem Held.times_local (w : Held d g L C) (s : Letters d g lo hi)
    (split : L = lo + hi) (tgt : Target g q)
    (step : d.F x 0 (fun t => (g t).Step)) (room : m ≤ n) (hn : n < r) :
    d.F (x * C n) m (fun t p => p ≠ q t) := by
  have b := (w.mark s split hn).read s.pos le_rfl room
  rw [mul_comm]
  refine d.coarse b step ?_
  intro t u y hu hy he
  exact hu ((tgt t n room hn.le).2.2 hn u y hy he)

end UniformDigits.Weight.Tag
