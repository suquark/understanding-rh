import RH.Analysis.PrimeCounts.PrimeSum
import RH.Primes.Rounding.WindowBound
import RH.Analysis.PrimeCounts.WindowShift
import RH.Analysis.PrimeCounts.WindowTail

/-! The same prime weight occurs in the arithmetic comparison and the full
sum. At the selected station only the omitted primes have to be estimated. -/
noncomputable section
open Finset Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk

private lemma primeWeight (p : Nat.Primes) :
    0 ≤ dLog p ∧ dLog p ≤ log p.val / p.val ∧ dLog p ≤ 1 := by
  have ht : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have hp := zero_lt_one.trans ht
  have lg := log_pos ht
  have ub : dLog p ≤ log p.val / p.val := by
    unfold dLog
    field_simp
    linarith
  exact ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg _)) lg.le,
    ub,ub.trans ((div_le_one hp).mpr (by linarith [log_le_sub_one_of_pos hp]))⟩

/-- Fill gaps in a finite prime list using the telescoping differences
L/(n-1) - L/n. The induction keeps only the first unused lower bound. -/
private lemma primeSquares {L : ℝ} (hl : 0 ≤ L) (S : Finset Nat.Primes)
    {D : ℕ} (hd : 0 < D) (lo : ∀ p ∈ S, D < p.val) :
    ∑ p ∈ S, L/(p.val:ℝ)^2 ≤ L/D := by
  let : LinearOrder Nat.Primes := inferInstanceAs (LinearOrder {p : ℕ // Nat.Prime p})
  induction S using Finset.induction_on_min generalizing D with
  | empty => rw [sum_empty]; positivity
  | insert p S lt ih =>
    have b : (D:ℝ)+1 ≤ p.val := by exact_mod_cast lo p (mem_insert_self p S)
    have h := ih p.property.pos (fun j hj => lt j hj)
    rw [sum_insert (fun h => (lt p h).false)]
    apply (add_le_add_right h (L/(p.val:ℝ)^2)).trans
    have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    have step : (1:ℝ)/(p.val:ℝ)^2 + 1/p.val ≤ 1/D := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right b hp.le]
    simpa only [mul_add,mul_one_div] using mul_le_mul_of_nonneg_left step hl

/-- The cut profile is the exact one tested by fractional_bound_at.
The full prime series converges and the discarded mass is at most exp(-T). -/
theorem primeTail {α T g c u w : ℝ} {k : ℕ}
    (width : 8*g*T = w) (hg : 0 < g) (hg' : g ≤ 1/16)
    (ha : 0 < α) (ht : 0 < T) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hk : k = ⌊α*T⌋₊) (budget : 1 ≤ α*g^2)
    (big : (1+1/(4*g))*exp (4*g*(α*c)) ≤ exp (4*T-1)) :
    let f := fun p : Nat.Primes => dLog p * win (α*(log p.val+u)) (α*c) k
    HasSum f (primeSum α c u k) ∧
      primeSum α c u k ≤ (∑' p : Nat.Primes, dLog p *
        (if |log p.val-T+u| ≤ w then profile α T c k (log p.val-T+u) else 0)) + exp (-T) := by
  intro f
  let a := fun p : Nat.Primes => dLog p *
    (if |log p.val-T+u| ≤ w then profile α T c k (log p.val-T+u) else 0)
  have hx (p : Nat.Primes) : 0 ≤ log p.val+u :=
    add_nonneg (log_nonneg (by exact_mod_cast p.property.one_le)) hu
  have nn (p : Nat.Primes) := win_nn (mul_nonneg ha.le (hx p)) (mul_nonneg ha.le hc) k
  have anf : ∀ p, 0 ≤ a p ∧ f p ≤ a p + exp (-T)/(p.val:ℝ)^2 := by
    intro p
    unfold a f
    split
    · rw [translate k hc (hx p)]
      exact ⟨mul_nonneg (primeWeight p).1 (nn p),le_add_of_nonneg_right (by positivity)⟩
    · rename_i h
      rw [← width,not_le,lt_abs] at h
      have far : (1+8*g)*T ≤ log p.val+u ∨ log p.val+u ≤ (1-8*g)*T := by
        rcases h with hi|lo
        · left; linarith
        · right; linarith
      rw [mul_zero,zero_add]
      refine ⟨le_rfl,(mul_le_of_le_one_left (nn p) (primeWeight p).2.2).trans ?_⟩
      apply (tail hg hg' ha ht (hx p) hc hk budget big far).trans
      have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
      rw [←exp_log (pow_pos hp 2),log_pow,←exp_sub,exp_le_exp]
      push_cast
      linarith
  have cutoff : Summable a := by
    refine (hasSum_sum_of_ne_finset_zero
      (s:=(range (⌈exp (T+w-u)⌉₊+1)).subtype Nat.Prime) (f:=a) ?_).summable
    intro p pout
    unfold a
    split
    · rename_i h
      have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
      have l : (p.val:ℝ) ≤ exp (T+w-u) :=
        (log_le_iff_le_exp hp).mp (by linarith [(abs_le.mp h).2])
      have b : p.val ≤ ⌈exp (T+w-u)⌉₊ := by exact_mod_cast l.trans (Nat.le_ceil _)
      exact (pout (mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le b)))).elim
    · exact mul_zero _
  have bound (S : Finset Nat.Primes) : ∑ p ∈ S, f p ≤ (∑' p, a p) + exp (-T) := by
    refine (sum_le_sum (fun p _ => (anf p).2)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (cutoff.sum_le_tsum S (fun p _ => (anf p).1))
      (by simpa using primeSquares (exp_pos (-T)).le S (by decide : 0 < 1) (fun p _ => p.property.one_lt))
  have total := summable_of_sum_le
    (show 0 ≤ f from fun p => mul_nonneg (primeWeight p).1 (nn p)) bound
  exact ⟨total.hasSum,total.tsum_le_of_sum_le bound⟩

def primeDelta (J : ℕ) : ℝ := 1 / (4*(J:ℝ)+200)
def primeKappa (J : ℕ) : ℝ := ((J:ℝ)-1) / (2*(J:ℝ)+100)

/-- Onset in the variable T = log X. -/
def primeCut (J : ℕ) (α c : ℝ) : ℝ :=
  let g := primeDelta J / 8
  let N := ⌈4*α⌉₊
  max (((2*N^2:ℕ):ℝ) / α) ((log ((1+1/(4*g))*exp (4*g*(α*c)))+1)/4)

theorem primeLog (J : ℕ) {b : ℕ} (hb : 1 < b) :
    log (Xval b (b^J)) = (2*(J:ℝ)+100) * log b := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast zero_lt_one.trans hb
  unfold Xval
  rw [Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  ring

theorem primeRatio (J : ℕ) {b : ℕ} (hb : 1 < b) :
    (b:ℝ)/((b^J:ℕ):ℝ) = exp (-primeKappa J * log (Xval b (b^J))) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast zero_lt_one.trans hb
  rw [primeLog J hb,Nat.cast_pow,←exp_log (div_pos hp (pow_pos hp J)),
    log_div hp.ne' (pow_pos hp J).ne',log_pow]
  unfold primeKappa
  congr 1
  field_simp
  ring

private theorem primeScaledTail {m b : ℕ} (hm : 0 < m) (hb : 1 < b) :
    exp (-log (Xval b m)) ≤ 1/(m:ℝ) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have mp1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have bp : 1 < (b:ℝ) := by exact_mod_cast hb
  have lo : (m:ℝ) ≤ Xval b m := by
    unfold Xval
    exact (le_self_pow₀ mp1 (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ bp.le))
  rw [exp_neg,exp_log (mp.trans_le lo),←one_div]
  exact one_div_le_one_div_of_le mp lo

/-- A finite-scale form of the translated bound with explicit onset. -/
theorem prime_bound_at (q J r : ℕ) (hq : 1 < q) (hJ : 100000 ≤ J)
    (α : ℝ) (hα : 256 ≤ α * (primeDelta J)^2)
    (b : ℕ) (h : Round.roundCut q J r ≤ b)
    (onset : primeCut J α (log q) ≤ log (Xval b (b^J)))
    (H : Band) (hH : H.carrier ⊆ Set.Icc (1:ℝ) b)
    (B : ℝ) (cap : B ≤ log q + (b:ℝ)/(b^J:ℕ) + 1/(2*((b^J:ℕ):ℝ)))
    (low : PureCheck r b (b^J) q H dLog B) :
    ∃ s ∈ DilationGrid.stations r q b (b^J) H, 0 ≤ log s ∧ log s ≤ log b ∧
      primeSum α (log q) (log s) ⌊α * log (Xval b (b^J))⌋₊ - log q ≤
        2 * exp (-primeKappa J * log (Xval b (b^J))) := by
  have jb : J ≤ b := le_trans (by omega : J ≤ 2000*J)
    ((Nat.le_pow (by decide : 0 < 2)).trans (max_le_iff.mp (max_le_iff.mp h).2).2)
  have hb : 1 < b := by omega
  have b1 : 1 < (b:ℝ) := by exact_mod_cast hb
  have b2 : 2 ≤ (b:ℝ) := by exact_mod_cast (show 2 ≤ b by omega)
  have hm : 0 < b^J := pow_pos (zero_lt_one.trans hb) J
  have mp : 0 < ((b^J:ℕ):ℝ) := by exact_mod_cast hm
  have hc : 0 ≤ log q := log_nonneg (by exact_mod_cast hq.le)
  have ha : 0 < α := by
    by_contra! hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg (primeDelta J))]
  let T := log (Xval b (b^J))
  let k := ⌊α*T⌋₊
  let N := ⌈4*α⌉₊
  let g := primeDelta J / 8
  have hg : 0 < g := by unfold g primeDelta; positivity
  have hg' : g ≤ 1/16 := by
    unfold g primeDelta
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) J]
  have budget : 1 ≤ α*g^2 := by unfold g; linarith
  have hT : 0 < T := by
    unfold T
    rw [primeLog J hb]
    exact mul_pos (by positivity) (log_pos b1)
  have width : 8*g*T = log b/2 := by
    unfold T g primeDelta
    rw [primeLog J hb]
    field_simp
    ring
  obtain ⟨onN,onG⟩ := max_le_iff.mp onset
  have hk : 2*N^2 ≤ k := Nat.le_floor (by
    rw [mul_comm α]
    exact (div_le_iff₀ ha).mp onN)
  have big : (1+1/(4*g))*exp (4*g*(α*log q)) ≤ exp (4*T-1) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    change (log ((1+1/(4*g))*exp (4*g*(α*log q)))+1)/4 ≤ T at onG
    linarith
  have outer : H.carrier ⊆ Set.Icc (1/(b:ℝ)) b :=
    fun _ hs => ⟨(div_le_self zero_le_one b1.le).trans (hH hs).1,(hH hs).2⟩
  obtain ⟨s,hs,upper⟩ := fractional_bound_at q J r hq hJ b h dLog
    (fun p => (primeWeight p).1) (fun p => (primeWeight p).2.1) H outer B low
    (profile α T (log q) k) (fun _ =>
      sub_nonneg.mpr (anti ha T k (le_add_of_nonneg_right hc)))
    (profile_lip T _ ha (Nat.le_ceil _) hk) (fun x t => subprob T x k ha hc t)
  have hp := hH hs.1
  have hu := log_nonneg hp.1
  refine ⟨s,hs,hu,log_le_log (zero_lt_one.trans_le hp.1) hp.2,?_⟩
  have full := (primeTail width hg hg' ha hT hu hc
    (show k = ⌊α*T⌋₊ by rfl) budget big).2.trans (add_le_add upper (primeScaledTail hm hb))
  rw [←primeRatio J hb]
  have cost : (b:ℝ)/((b^J:ℕ):ℝ) + 1/(2*((b^J:ℕ):ℝ)) + 1/(2*((b^J:ℕ):ℝ)) +
      1/((b^J:ℕ):ℝ) ≤ 2 * ((b:ℝ)/((b^J:ℕ):ℝ)) := by field_simp; linarith
  change primeSum α (log q) (log s) k - _ ≤ _
  linarith only [full,cap,cost]

/-- At every fixed J the logarithmic scale diverges with b. -/
theorem primeLog_tendsto (J : ℕ) :
    Tendsto (fun b : ℕ => log (Xval b (b^J))) atTop atTop := by
  have hb : Tendsto (fun b : ℕ => log (b:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply (hb.const_mul_atTop (show 0 < 2*(J:ℝ)+100 by positivity)).congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with b h
  exact (primeLog J h).symm

/-- The additional analytic threshold is independent of r and H. -/
theorem prime_bound_eventually (q J : ℕ) (hq : 1 < q) (hJ : 100000 ≤ J)
    (α : ℝ) (hα : 256 ≤ α * (primeDelta J)^2) :
    ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, Round.roundCut q J r ≤ b →
    ∀ H : Band, H.carrier ⊆ Set.Icc (1:ℝ) b →
    ∀ B : ℝ, B ≤ log q + (b:ℝ)/(b^J:ℕ) + 1/(2*((b^J:ℕ):ℝ)) →
    PureCheck r b (b^J) q H dLog B →
    ∃ s ∈ DilationGrid.stations r q b (b^J) H, 0 ≤ log s ∧ log s ≤ log b ∧
      primeSum α (log q) (log s) ⌊α * log (Xval b (b^J))⌋₊ - log q ≤
        2 * exp (-primeKappa J * log (Xval b (b^J))) := by
  filter_upwards [(primeLog_tendsto J).eventually_ge_atTop
    (primeCut J α (log q))] with b onset
  exact fun r h => prime_bound_at q J r hq hJ α hα b h onset

end Disk
