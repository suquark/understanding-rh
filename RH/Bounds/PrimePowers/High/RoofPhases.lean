module
public import RH.Bounds.PrimePowers.High.NumericHistory

/-! The last block contains every midpoint of the log period.
The integer chosen for each midpoint may be arbitrary. It changes
the power of ell in the certificate, not the covered residue class. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.History
open Real Filter Topology
namespace Round
variable (u : Round) (K : ℕ)

theorem positive (he : 1 < u.ell) (hn : 0 < u.n) (count : ℕ) :
    ((u.run K count).pool u.n).positive := by
  refine ⟨Nat.mul_pos (by decide) hn,?_⟩
  intro x hx
  change x ∈ (u.run K count).values at hx
  induction count with
  | zero => simp [run] at hx
  | succ count ih =>
    simp only [run,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact phaseRad_pos he _ _ _
    · exact ih hx

theorem all_phases {count i : ℕ} (hi : i < count) :
    ∃ j, phaseRad u.ell u.n i j ∈ (u.run K count).values := by
  induction count with
  | zero => omega
  | succ count ih =>
    simp only [run,List.mem_cons]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact ⟨_,Or.inl rfl⟩
    obtain ⟨j,h⟩ := ih lt
    exact ⟨j,Or.inr h⟩

theorem covers_period (r : Radius) (he : 1 < u.ell)
    (hwide : log u.ell ≤ 2*r.inner*u.n) :
    ∀ s : ℝ, 1 ≤ s → ∃ j : ℕ, ∃ y ∈ (u.run K u.n).values,
      s / (u.ell:ℝ) ^ j ∈ (Batch.mk .third (center (2*u.n) y)).core r := by
  let n := u.n
  have hell : 1 < (u.ell:ℝ) := by exact_mod_cast he
  have hell' := log_pos hell
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    change log (u.ell:ℝ) ≤ 2*r.inner*n at hwide
    rw [h,Nat.cast_zero,mul_zero] at hwide
    exact hell'.not_ge hwide
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let mesh := log (u.ell:ℝ) / n
  have hm : 0 < mesh := div_pos hell' hn'
  have hmesh : mesh ≤ 2 * r.inner := (div_le_iff₀ hn').mpr hwide
  intro s hs
  have hs' : 0 < s := one_pos.trans_le hs
  let k : ℕ := ⌊log s / mesh⌋₊
  have hk₁ : (k : ℝ) * mesh ≤ log s :=
    (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg (log_nonneg hs) hm.le))
  have hk₂ : log s < (k + 1 : ℝ) * mesh :=
    (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
  let i := k % n
  let j := k / n
  have hdiv : (i : ℝ) + n * (j : ℝ) = k := by exact_mod_cast Nat.mod_add_div k n
  obtain ⟨a, ha⟩ := u.all_phases K (Nat.mod_lt k hn)
  have hmidi : phase n (log (u.ell:ℝ)) i = i * mesh + mesh/2 := by
    change ((i % n : ℕ) : ℝ) * mesh + mesh / 2 = _
    rw [Nat.mod_eq_of_lt (show i < n from Nat.mod_lt k hn)]
  have hpow : 0 < (u.ell:ℝ) ^ (j + a) := pow_pos (one_pos.trans hell) _
  refine ⟨j + a, _, ha, Batch.mem_core.mpr ⟨div_pos hs' hpow, ?_⟩⟩
  dsimp only
  rw [phase_center he hn,hmidi]
  simp only [log_div hs'.ne' hpow.ne', log_pow, Nat.cast_add]
  have hsub :
      log s - (j + a : ℝ) * log (u.ell:ℝ) - (i * mesh + mesh/2 - a * log (u.ell:ℝ)) =
        log s - k * mesh - mesh/2 := by
    rw [← hdiv, show log (u.ell:ℝ) = mesh * n from (div_mul_cancel₀ _ hn'.ne').symm]
    ring
  rw [hsub, abs_le]
  constructor <;> linarith

end Round

theorem later_positive (q b m A d : ℕ) (pick : Select) (D : Finset (ℚ × ℚ))
    {ell n : ℕ} (he : 1 < ell) (hn : 0 < n) :
    let book := clusters q b m ell n A d pick D
    book.middle.positive ∧ book.last.positive := by
  unfold clusters
  dsimp only
  exact ⟨Round.positive _ _ he hn _, Round.positive _ _ he hn _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.History
end
