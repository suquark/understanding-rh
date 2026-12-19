module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Geometry.Defs
public import RH.Geometry.Reflection.Pages.Data
import RH.Tactics.Pulse

/-!
# Mirror sites in the pulse
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open scoped Classical
open Reflection.Mirror

/-- Pulse input and controller sites are admissible for the mirror estimate. -/
theorem mirrorData {q : ℕ} (p : Params q) :
    MirrorData p.T p.W p.Kinsites p.Ssites where
  one_le := by pulse_bound p
  wide := by pulse_bound p
  reach := by pulse_bound p
  origin := by simp [Kinsites]
  bottom := Finset.mem_insert_self ..
  top := Finset.mem_insert_of_mem (by simp)
  lower := by
    have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
    intro x hx
    simp only [Ssites,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [he]
  axis := by
    have ht : p.T ≤ 3*p.extent := by pulse_bound p unfold [extent]
    exact ⟨-(3*p.extent), 3*p.extent, neg_le_neg ht, ht, by simp [Ssites], by simp [Ssites]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
