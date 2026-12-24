import RH.Primes.Search.WideBase
import RH.Bounds.PrimePowers.Sensors.RampTicketBase

/-! A cut loses at most 1/M at either end. Use half-open intervals
so that a shared endpoint contributes to exactly one interval. -/

open Real Finset Disk.Binary Disk.Binary.Sensor
open RampBand (seed)
open RampTicket (cut cut_pos)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace RampWindow.Wide
variable {J t H : ℕ} {x : ℝ} {A : Band}

theorem scale_x (pass : Passed J t H) (hx : 0 < x)
    (cover : ∀ y ∈ A.carrier, x*left J t H ≤ y ∧ y ≤ x*right J t H) :
    (keep (m J t))^2 * A.logLength - (A.card:ℝ)*(2/M J t) ≤ A.weight x dLog := by
  let P (z : ℝ × ℝ) := between (z.1/x) (z.2/x)
  have hit {z : ℝ × ℝ} {p : Nat.Primes} (hp : p ∈ P z) :
      z.1 < x*p.val ∧ x*p.val ≤ z.2 := by
    simpa only [P,mem_between,div_lt_iff₀' hx,le_div_iff₀' hx] using hp
  have disj : (A.intervals : Set (ℝ × ℝ)).PairwiseDisjoint P := by
    intro a ha b hb ne
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    rcases A.separated a ha b hb ne with h|h
    · exact (hit hq).1.not_ge ((hit hp).2.trans h)
    · exact (hit hp).1.not_ge ((hit hq).2.trans h)
  have sub : A.intervals.biUnion P ⊆ A.primes x := by
    intro p hp
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp hp
    exact A.mem_primes.mpr (A.interval_subset hz ⟨(hit h).1.le,(hit h).2⟩)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun p _ _ => (dLog_pos p).le)
  rw [sum_biUnion disj,Band.logLength,Band.card,mul_sum,←nsmul_eq_mul,
    ←sum_const,←sum_sub_distrib]
  refine sum_le_sum fun z hz => ?_
  have h := A.lt z hz
  have l := (cover _ (A.interval_subset hz (Set.left_mem_Icc.mpr h.le))).1
  have r := (cover _ (A.interval_subset hz (Set.right_mem_Icc.mpr h.le))).2
  have b := pass ((le_div_iff₀' hx).mpr l) (div_lt_div_of_pos_right h hx)
    ((div_le_iff₀' hx).mpr r)
  rw [log_div ((A.pos z hz).trans h).ne' hx.ne',log_div (A.pos z hz).ne' hx.ne',
    sub_sub_sub_cancel_right] at b
  exact b

theorem scan_mass (pass : Passed J t H) (fit : offset J t ≤ H)
    (hx : x ∈ Set.Icc (cut (m J t+extra) H) (seed H))
    (cover : ∀ y ∈ A.carrier, 1/((b t:ℝ)*X J t) ≤ y ∧ y ≤ b t) :
    (keep (m J t))^2 * A.logLength - (A.card:ℝ)*(2/M J t) ≤ A.weight x dLog := by
  apply scale_x pass ((cut_pos _ _).trans_le hx.1)
  have hb : 0 < (b t:ℝ) := Nat.cast_pos.mpr (b_pos _)
  have hX : 0 < (X J t:ℝ) := Nat.cast_pos.mpr (X_pos ..)
  have first : seed H * left J t H ≤ 1/((b t:ℝ)*X J t) := by
    rw [left_eq fit,seed,σ,Nat.mul_one]
    field_simp
    norm_num
  have last : (b t:ℝ) ≤ cut (m J t+extra) H * right J t H := by
    rw [right_eq fit,cut,seed,σ,Nat.mul_one,pow_add (2:ℝ) H (m J t+extra+6)]
    field_simp
    norm_num
  intro y hy
  obtain ⟨a,b⟩ := cover y hy
  exact ⟨(mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg _)).trans (first.trans a),
    b.trans (last.trans (mul_le_mul_of_nonneg_right hx.1 (Nat.cast_nonneg _)))⟩

end RampWindow.Wide
