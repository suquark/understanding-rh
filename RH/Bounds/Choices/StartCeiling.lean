module
public import RH.Bounds.Stage.StageRoot
public import RH.Digits.Recovery.Signals.LabelBook
public import RH.Bounds.Reading.ExactFinal
import all RH.Bounds.Reading.ExactFinal
import Mathlib.Tactic.Linarith

/-! The number N of output rows plus low copies is positive. The
temperature must dominate N times every intercept and N itself. Each
intercept b has a known rational power, so the least admissible integer
uses only one integer root and one rational equality per row. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Activation.Extraction DigitLabels
namespace ExactPrice.Temperatures

def Height.ceiling (v : Height) (N : ℕ) : ℕ :=
  let t := v.steps (N-1)
  if (t:ℚ) ^ v.k = (N:ℚ) ^ v.k * v.rad then t else t+1

theorem Height.Matches.ceiling_le {v : Height} {s : Tent} (h : v.Matches s)
    {N : ℕ} (hn : 0 < N) (k : ℕ) :
    v.ceiling N ≤ k ↔ (N:ℝ) * s.row.b ≤ k := by
  let t := v.steps (N-1)
  let x := (N:ℝ) * s.row.b
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) h.positive.le
  have hf : t = ⌊x⌋₊ := by
    rw [show t = _ from h.floor (N-1)]
    rw [← Nat.cast_succ, show (N-1).succ = N by omega]
  have eq : (t:ℚ) ^ v.k = (N:ℚ) ^ v.k * v.rad ↔ (t:ℝ) = x := by
    rw [← Rat.cast_inj (α:=ℝ),Rat.cast_pow,Rat.cast_natCast,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_natCast,← h.eq,←mul_pow]
    exact pow_left_inj₀ (Nat.cast_nonneg _) hx h.pos.ne'
  change (if (t:ℚ) ^ v.k = (N:ℚ) ^ v.k * v.rad then t else t+1) ≤ k ↔ x ≤ k
  split
  next e =>
    rw [←eq.mp e]
    exact Nat.cast_le.symm
  next e =>
    have ht : (t:ℝ) < x := lt_of_le_of_ne (by rw [hf]; exact Nat.floor_le hx) (mt eq.mpr e)
    constructor
    · intro hk
      have below : x < t+1 := by rw [hf]; exact Nat.lt_floor_add_one x
      exact below.le.trans (by exact_mod_cast hk)
    · intro hk
      exact Nat.succ_le_of_lt (by exact_mod_cast ht.trans_le hk)

def startAt {I : Type} (ids : Labels I) (H : I → Height) (N : ℕ) : ℕ :=
  max N ((ids.all.map fun i => (H i).ceiling N).toFinset.sup id)

theorem startAt_pos {I : Type} (ids : Labels I) (H : I → Height) {N : ℕ} (hn : 0 < N) :
    0 < startAt ids H N := lt_of_lt_of_le hn (le_max_left ..)

theorem startAt_le {L R : Type} (T : Sensors R L) (ids : Labels T.I)
    (H : T.I → Height) (h : ∀ i, (H i).Matches (T.tent i))
    {N : ℕ} (hn : 0 < N) (k : ℕ) :
    startAt ids H N ≤ k ↔ (N:ℝ) * roof T ≤ k := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [startAt,max_le_iff,Finset.sup_le_iff,←le_div_iff₀' pos,roof,Finset.sup'_le_iff]
  constructor
  · rintro ⟨cap,all⟩ i _
    rw [le_div_iff₀' pos]
    cases i with
    | none => simpa only [Option.elim,mul_one] using (Nat.cast_le.mpr cap : (N:ℝ) ≤ k)
    | some j =>
      exact ((h j).ceiling_le hn k).mp (all _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨j,ids.cover j,rfl⟩)))
  · intro cap
    constructor
    · have u := (le_div_iff₀' pos).mp (cap none (Finset.mem_univ _))
      simpa only [Option.elim,mul_one,Nat.cast_le] using u
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ((h i).ceiling_le hn k).mpr ((le_div_iff₀' pos).mp (cap (some i) (Finset.mem_univ _)))

end ExactPrice.Temperatures
end
