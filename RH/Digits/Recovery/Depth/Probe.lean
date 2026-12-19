module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Tactics.Pulse

public import RH.Digits.Recovery.Depth.ProbeSpec
import RH.Digits.Recovery.Geometry.Support
import Mathlib.FieldTheory.Finite.Basic
import RH.Digits.Recovery.Depth.Potential

/-!
# Propagation of probe depth

We instantiate the propagation induction with the target depth given
by `potential`: this propagates by infimal convolution because of

* evaluation of one active line, in a multiplication at a retained packet,
* a Lipschitz estimate, in an application of the controller.

For the scrambled input we additionally use the power rule at
the prime-power exponent `k`, separately from the induction.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor Probes Set Propagate

variable {q : ℕ} (p : Params q) {E : Type} {V : View Plane E} {d : Depth q E}

/-- Attain the convex potential on the region. -/
private def probing (hs : d.Supports V) : Propagator (depthWindow p) V (ZMod q) where
  Good i x U := d.Has (d.ι x) (U.indicator (potential p i))
  subset hx hsub := by
    refine hx.nonneg.mono fun P => indicator_apply_le' (fun hp => ?_)
      (fun _ => le_max_right ..)
    rw [indicator_of_mem (hsub hp)]
    exact le_max_left ..
  union hx hy := (hx.sup hy).mono indicator_union_le
  zero := by rw [map_zero]; exact d.zero _
  sub hx hy := by rw [map_sub]; exact hx.sub_same hy
  wall hx hi := (hs hx).mono (indicator_wall (p := p) (fun _ => potential_le p hi))
  mul {A B _ _ _ _ _} ha hb _ _ hx hy hi hik hgeom := by
    rw [map_mul]
    -- Use the better of support and propagated depth on each side.
    refine (hx.sup (hs ha)).mul (hy.sup (hs hb)) fun X Y => ?_
    refine via_small p (fun hp => potential_le p hik hp.1)
      (le_max_of_le_right (A.support_nonneg X))
      (le_max_of_le_right (B.support_nonneg Y)) ?_
    intro hp hX hY
    obtain ⟨hXb, hYb⟩ := hgeom X Y hp (max_le_iff.mp hX).2 (max_le_iff.mp hY).2
    rw [indicator_of_mem hXb, indicator_of_mem hYb]
    exact (affine_product p X Y hi).trans (add_le_add (le_max_left ..) (le_max_left ..))
  bit {K _ _ _ _} hz hw _ hx hi hik := by
    rw [map_mul]
    refine (hs hz).mul hx.nonneg fun X Y => ?_
    refine via_small p (potential_le p hik) (K.support_nonneg X) (le_max_right ..) ?_
    intro hp hX _
    rw [indicator_of_mem (hw.step hi hp hX)]
    exact (potential_shift p hw X Y hi).trans (add_le_add le_rfl (le_max_left ..))

private theorem seedBase_eq :
    p.seedBase = ((depthWindow p).band 1 0).indicator (potential p 1) := by
  funext P
  simp [Params.seedBase, indicator, Window.band, potential, depthWindow]

/-- The same depth survives all choices of the local index.
Only an upper bound on the change of G under a shift is needed. -/
public theorem reindex_depth {n : ℕ} {π : E → Equiv.Perm (Fin n)}
    {Y : Sig n E (ZMod q)} {G : Plane → ℝ} {K : Cell}
    (hs : d.Supports V) (hc : V.center.HoldsOn K π)
    (hG : ∀ U W, G (U + W) ≤ K.support U + G W)
    (hy : ∀ l, d.Has (d.ι (Y l)) G) :
    ∀ j, d.Has (d.ι (scramble π Y j)) G := by
  intro j
  rw [scramble_apply_eq_sum, map_sum]
  refine Depth.sum fun l _ => ?_
  rw [map_mul]
  exact (hs (hc.map (fun τ => if l = τ.symm j then (1:ZMod q) else 0))).mul (hy l) hG

/-- The probe version needs input depth only on the part of the initial band
where the input cell supplies at most one unit of depth. -/
private theorem seed_thin {n : ℕ} {s : Setup p V n (ZMod q)} (hs : d.Supports V)
    (hy : ∀ j, d.Has (d.ι (s.Y j))
      (((depthWindow p).band 1 0 ∩ thin p p.Kin).indicator (potential p 1))) :
    ∀ {i h x}, Derived s i h x → i ≤ p.k → h * (p.B ^ 8)⁻¹ ≤ p.eta / 4 →
      ∀ j, d.Has (d.ι (x j)) (p.seedDep i) := by
  intro i h x dx hi hh j
  have hx := (probing p hs).propagate_thin dx hi hy j
  change d.Has _ _ at hx
  refine hx.nonneg.mono fun P => ?_
  unfold Params.seedDep
  split
  · rename_i hgood
    have hb : P ∈ (depthWindow p).band i h := margin_trims p hh hgood
    rw [indicator_of_mem hb]
    exact le_max_left ..
  · exact le_max_right ..

public theorem probePropagation : ProbePropagation where
  seed {q p E V n} s {d} hs hY := by
    rw [seedBase_eq] at hY
    intro i h x dx hi hh j
    exact seed_thin p (s := s) hs
      (fun l => (probing p hs).subset (hY l) Set.inter_subset_left)
      dx hi (by pulse_bound p [hh]) j
  base {q _ p E V n} s {d} hs X hX hY j := by
    let G : Plane → ℝ := fun P => p.c * X (P 0)
    have step : ∀ U W, G (U + W) ≤ p.S.support U + G W := by
      intro U W
      simpa only [G,mul_one,div_one] using lipschitz_shift p hX (wide_controller p) U W zero_lt_one
    -- Apply Frobenius to the actual signal, with no choice of a column.
    obtain ⟨a,hk⟩ := p.k_pow
    have h := (reindex_depth hs s.hctrl step hY j).pow a
    have hpow : (scramble s.ctrl s.Y j) ^ (q ^ a) = scramble s.ctrl s.Y j := by
      funext e
      exact ZMod.pow_card_pow _
    rw [← map_pow, hpow, ← Nat.cast_pow, ← hk] at h
    refine h.mono fun P => ?_
    change _ ≤ _ * (_ * X ((p.k:ℝ)⁻¹ * P 0))
    rw [div_eq_inv_mul]
    exact le_of_eq (by ring)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
