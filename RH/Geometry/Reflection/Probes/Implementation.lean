module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Readout.Defs
import RH.Coefficients.Masks.Approx

/-!
# A mask for each requested profile

Given a common tolerance d > 0, `stage_spec` assigns a mask to
each occurrence. Its profile is everywhere between f − d and
f − d/2. The upper margin leaves room to use approximate reads
in later cost comparisons.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {E α : Type}

/-- Generate a mask for each occurrence. The upper error is the common
strict allowance for the next comparison. -/
theorem stage_spec (f : α → PL) {d : ℝ} (hd : 0 < d) :
    ∃ M : α → Mask, (∀ i P, (M i).profile P ≤ f i P - d/2) ∧
      ∀ i P, f i P - d ≤ (M i).profile P := by
  have clause (i : α) : ∃ M : Mask, ∀ P,
      f i P - d ≤ M.profile P ∧ M.profile P ≤ f i P - d/2 := by
    obtain ⟨M, _, lo, hi⟩ := Mask.from_rows (fun _ : Unit => f i) hd
    refine ⟨M, fun P => ⟨?_, hi () P⟩⟩
    rw [Mask.profile, PL.finInf_apply]
    exact le_finInf fun c => lo c P
  choose M h using clause
  exact ⟨M, fun i P => (h i P).2, fun i P => (h i P).1⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
