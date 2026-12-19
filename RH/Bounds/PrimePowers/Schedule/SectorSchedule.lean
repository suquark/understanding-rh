module
public import RH.Bounds.PrimePowers.Schedule.SectorBatch
import all RH.Bounds.PrimePowers.High.Bridge
public import RH.Prices.Places.Sensors.SectorThermal
public import RH.Bounds.PrimePowers.High.Once
public import RH.Bounds.PrimePowers.Sensors.Fresh
import all RH.Bounds.PrimePowers.Sensors.Fresh
import all RH.Bounds.PrimePowers.Gain.Slices
import RH.Bounds.PrimePowers.High.Install

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField Primes
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical 
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    {q : ℕ} {P : ScaleParams} {s : Scale q P}
    {n : ℕ} (z : Fin n → L → 𝓞 ℚ)

/-- Installed on exactly the clusters chosen by the given window
algorithm. There are no auxiliary-field certificates in the input. -/
theorem scheduled_point [NeZero n]
    {A : ℕ} (C : ℝ) {W : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hc : P.c = 1 / (2*A)) (hW : C ≤ W)
    (s : Scale q P)
    (hb : baseCut A P.J ≤ s.b) (hu : expCut A (Module.finrank ℚ ℚ) W ≤ s.u) :
    ∀ (DH : Finset (ℚ × ℚ)),
    s.H.intervals = DH.image (fun p => ((p.1:ℝ),(p.2:ℝ))) →
    BandExcess s.b s.m q s.H s.core (Module.finrank ℚ ℚ) dLog →
    ∀ ell : ℕ, 1 < ell →
    ∀ pick, GridJoint s (Module.finrank ℚ ℚ) (slots A s.m ell) (log ell) pick →
    0 ≤ height s (Module.finrank ℚ ℚ) C →
    let book := History.clusters q s.b s.m ell (slots A s.m ell) A (Module.finrank ℚ ℚ)
      pick DH
    let T := install (shape (radius P)) z S book.hist
    ∀ {low high : ℚ}, (high:ℝ) = (radius P).inner/2 →
    (∀ j l, WidthLE (z j l) (height s (Module.finrank ℚ ℚ) C)) →
    Shared Z i V S (n * budget s) → JointWidth s V S z low →
    ∀ᶠ t : ℝ in atTop, Costs (plus Z) (point i V T t) (point i V S t) (3*n+1) := by
  have hd : 0 < Module.finrank ℚ ℚ := Module.finrank_pos
  have hs := record_schedule s hq hd hA hc hW hb hu
  intro DH hH exc ell hell pick joint hh
  have hn : 0 < slots A s.m ell := lt_min (pow_pos s.m_pos _) (by positivity)
  obtain ⟨good,cap,run⟩ := hs ell _ DH hH _ joint exc hell hn (min_le_left ..)
  let hist := (History.clusters q s.b s.m ell (slots A s.m ell)
    A (Module.finrank ℚ ℚ) pick DH).hist
  intro book T low high high_eq width paid tags
  have est := finite_plan Z i V S z hh cap run hA hc good ⟨[],rfl⟩
    (NeZero.pos n) width paid high_eq tags
  filter_upwards [est] with t h
  refine h.mono ?_
  have hr : 0 ≤ (Gain.residue hist.length : ℝ) := by unfold Gain.residue; positivity
  have h0 : (Gain.residue 0 : ℝ) = 1 := by norm_num [Gain.residue]
  rw [List.length_nil,h0]
  exact sub_le_self _ hr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
