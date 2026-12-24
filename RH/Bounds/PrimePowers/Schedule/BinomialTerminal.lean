-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Schedule.TermSchedule
import RH.Bounds.PrimePowers.Schedule.TermLaunch
import RH.Bounds.PrimePowers.Schedule.TerminalBudget
import RH.Bounds.PrimePowers.Schedule.RampSingleBandBase
import RH.Digits.Recovery.BinomialRamp
import RH.Bounds.PrimePowers.Schedule.BinaryExchangeInstalled

/-! One product of sectors uses the short sensors at both places and
the long sensors at one. Only the original auxiliary system needs Shared. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Activation Thermal.Witness Primes
open Disk.Binary Disk.Binary.Sensor
open UniformDigits UniformDigits.BinaryCompute
open scoped Classical
namespace RampSingleBand

theorem arithmetic_rows {J t H : ℕ} {outer core B : Band}
    (initial : Initial J t outer core B) (ready : Ready J t core B H)
    (hj : 100000 ≤ J) (sz : BinaryExchange.Bounds J t extra)
    {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] {n : ℕ} {ρ : ℝ} {V : View Plane L}
    {S : Sensors (𝓞 ℚ) L} {y : Fin n → L → 𝓞 ℚ}
    (input : BinaryExchange.Supply (m J t) core V S y ρ)
    (radius : ρ ≤ Real.log (RampTicket.readRatio B))
    (cost : Shared Z i V S (n*((m J t:ℝ)^2*(b t:ℝ)^60)))
    (hw : ∀ l x, WidthLE (y l x) ((↑(m J t+extra:ℕ):ℝ)*log 2)) :
    ∀ᶠ z : ℝ in atTop, Costs (plus Z)
      (point i V (S ++ (BinaryUpper.batch y (first (B:=B)) ++
        RampTicket.stage J t y input.1 (m J t+extra) H)) z)
      (point i V S z) (n/2+1/4) := by
  let w := m J t + extra
  obtain ⟨step⟩ := ready.step
  obtain ⟨D,M,u,T,U,d₁,d₂,hd,hm,hu,e₁,e₂,h₁,h₂,c₁,c₂,r₁,r₂,t₁,t₂,cover,offers⟩ :=
    RampGeo.launch Z i V S initial hj sz input step radius hw (terminal_space hj sz.base)
  have one : 1 ≤ M := by rw [hm]; exact_mod_cast (show 1 ≤ D.card from Finset.card_pos.mpr hd)
  have hh : 0 ≤ (w:ℝ)*log 2 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have hR : 0 ≤ 8*log (m J t) := mul_nonneg (by norm_num) (zero_le_one.trans sz.log_large)
  have bill := RampTerminal.schedule Z i V S T U
    (half_pos (RampBand.seed_pos H)) (terminal_ratio hj ready.size)
    cost hh hR (by norm_num : (0:ℝ) ≤ 15) h₁ h₂ d₁ d₂ c₁ c₂ r₁ r₂ hm one hu t₁ t₂ offers
  rw [e₁,e₂] at bill
  filter_upwards [eventually_gt_atTop (0:ℝ),bill] with z hz paid
  refine ((cover z hz).trans paid).mono ?_
  rw [zero_add]
  exact add_le_add_left (terminal_reserve initial hj ready.size y input.1) _

open UniformDigits.BinomialRead

/-- A common family of fixed assignments for all retained rows, at every
sufficiently large temperature. Only the integer binomial values enter the rate. -/
theorem install_binomial {J t H : ℕ} {outer core B : Band}
    (initial : Initial J t outer core B) (ready : Ready J t core B H)
    (hj : 100000 ≤ J) (sz : BinaryExchange.Bounds J t extra)
    {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] {n : ℕ} {ρ : ℝ} {V : View Plane L}
    {S : Sensors (𝓞 ℚ) L} (y : Fin n → L → ℤ)
    (supply : BinaryExchange.Supply (m J t) core V S (fun a e => (y a e:𝓞 ℚ)) ρ)
    (cost : Shared Z i V S (n*((m J t:ℝ)^2*(b t:ℝ)^60)))
    (hw : ∀ a e, 0 ≤ y a e ∧ y a e < 2^(m J t+extra))
    {α : Type} [Fintype α] (M : α → Mask) (z : α → L → ℤ) (j : α → ℕ)
    (ok : Fits V S y M z j (m J t+extra) H) :
    ∀ᶠ τ : ℝ in atTop, Costs (plus Z)
      (rate (ints i) V M (letters (𝓞 ℚ) z j) τ)
      (point i V S τ) (2*n+1/4) := by
  have input : BinaryExchange.Supply (m J t) core V S (fun a e => (y a e:𝓞 ℚ))
      (min ρ (log (RampTicket.readRatio B))) := by
    refine ⟨lt_min supply.1 (log_pos (RampTicket.readRatio_gt B)),?_⟩
    intro W kept v hv a ha
    obtain ⟨Y,U,e,path,all⟩ := supply.2 W kept v hv a ha
    refine ⟨Y,U,e,path,fun j => ?_⟩
    obtain ⟨f,hf,ok'⟩ := all j
    exact ⟨f,hf,fun x hx h P hp close => ok' x hx h P hp (close.trans (min_le_left ..))⟩
  have stage := arithmetic_rows initial ready hj sz Z i input (min_le_right ..) cost
    (fun l e => BinaryUpper.output_width _ (hw l e))
  let A := BinaryUpper.batch (fun l e => (y l e:𝓞 ℚ)) (first (B:=B))
  filter_upwards [eventually_gt_atTop (0:ℝ), stage] with τ hτ paid
  have step := ramp Z i V S A y M z j J t input.1 (m J t+extra) H hτ ok
  refine (step.trans paid).mono ?_
  linarith only [Nat.cast_nonneg (α:=ℝ) n]

end RampSingleBand
end
