module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Tangent.API
import RH.Digits.Recovery.Tangent.Boost
import RH.Digits.Recovery.Circuits.Derived
import RH.Digits.Recovery.Geometry.Support
import RH.Tactics.Pulse

/-!
# Depth transfer (t:transfer)

We conclude by unpacking the input bounds in units of c and applying
the localization result.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)

namespace Tangent

variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {D : Depth q E}
  {n : ℕ} {s : Setup p V n (ZMod q)}

private theorem cell_depth (hsup : D.Supports V) {U : Cell} {x : Sig n E (ZMod q)}
    (hx : Held V U x) : Deep p (lift D x) U.support :=
  fun j => (hsup (hx j)).mono fun P =>
    mul_le_of_le_one_left (U.support_nonneg P) (by pulse_bound p)

private theorem short_context (hsup : D.Supports V)
    (hseed : ∀ {i h x}, Derived s i h x → i ≤ p.k → h ≤ 3 * p.k →
      ∀ j, D.Has (D.ι (x j)) (p.seedDep i)) : Context s D := by
  refine ⟨fun hx => cell_depth hsup hx, ?_⟩
  intro i h x hx hi hh
  have hband : Deep p (lift D x) (fun P => p.seedDep i P / p.c) :=
    fun j => (hseed hx hi hh j).mono fun _ => (mul_div_cancel₀ _ p.c_pos.ne').le
  refine ⟨hx.pos, hi, ((cell_depth hsup hx.held).sup hband).mono ?_⟩
  intro P
  unfold starting
  apply max_le_max _ le_rfl
  rw [mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
  exact max_le (p.Kcom.support_nonneg P) (p.Kcom_lower P)

end Tangent

/-- **Depth transfer** for the filtered pulse in a depth model. -/
public theorem depthTransfer : DepthTransfer := by
  intro q hq p E V n s D o ho hsup hseed
  exact (Tangent.short_context (s := s) hsup (fun dx hi hh => hseed dx hi (by omega))).boost ho

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
