module
public import RH.Bounds.Assembly.DirectTransfer
public import RH.Bounds.Assembly.DirectCollect
public import RH.Bounds.Assembly.DemandAmplify
public import RH.Bounds.Assembly.DemandPressure
public import RH.Bounds.PrimePowers.Readout.SmallFee
import all RH.Bounds.Reading.ExactFinal
import RH.Digits.Arithmetic.Basic
import RH.Bounds.PrimePowers.Readout.Join
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction PriceDescent Window Panel
open Unified.Observation
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}

open Real Activation.Extraction.Lane

variable {L : Type} (r : Lane (𝓞 ℚ) L)
    (hs : r.s = finalSite)
    (hc : ∀ᶠ x : ℝ in atTop, ∃ (n : ℕ) (i : Fin r.used.length),
      1 / 100 * (x / (p : ℝ) ^ n) ≤ (r.used.get i).W (x / (p : ℝ) ^ n))

/-- The unprojected comparison retains the original residue table. -/
def Paired.local_credit (D : Paired Z j ρ G) (a : Lane (𝓞 ℚ) L) (t : ℝ) :=
  Costs G
    (fun (_:Unit) _ => ‖a.s‖ * log (Nat.card (Set.range (fun z : a.b.Z => ρ z))))
    (D.sheet.net ρ (⊥ : View Plane a.b.Z) a.catalyst (fun _ z => (z:𝓞 ℚ)) t)
    (roof a.S / t)

include hs hc in
lemma auxiliary_credit (D : Paired Z j ρ G) {t : ℝ} (ht : 0 < t) :
    Costs (plus Z)
      (fun (_:Unit) _ => ‖r.s‖ * log (Nat.card (Set.range (fun z : r.b.Z => ρ z))))
      (auxiliaryRows j r t) (roof r.S / t) ∧ D.local_credit r t := by
  have bound := auxiliary_local r hs hc D ht
  exact ⟨D.direct_rates (⊥ : View Plane r.b.Z) r.catalyst (fun _ z => (z:𝓞 ℚ)) t
    (A:=fun _ => ‖r.s‖ * log (Nat.card (Set.range (fun z : r.b.Z => ρ z)))) bound,bound⟩

set_option maxHeartbeats 2200000 in
theorem Paired.row_lower [Fintype L] [Nonempty L] [NeBot (plus Z)]
    (w : ℚ ≃+* K) (ρ : 𝓞 ℚ →+* ZMod p)
    (i : ℚ →+* K)
    (Q : DigitPrime ℚ) (D : Paired Z (ints i) Q.res G) (d : ℝ) {m : ℕ}
    (hq : 8 ≤ log Q.q) (hs : 5 ≤ m)
    (hd : 125 * |d| ≤ m) (hm : Q.q ^ (5*m) ≤ p)
    {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
    (V : View Plane L) (lows : ι → Low Q L) (z : Fin n → L → 𝓞 ℚ)
    (T : Sensors (𝓞 ℚ) L)
    (labels : DigitLabels.Labels L)
    (hlows : ∀ a, T.Covers (lows a).x Q.q (lows a).v)
    (used : List Tent)
    (good : ∀ i h, T.Has (z i) (used.get h) ∧ (used.get h).Small d)
    (seen : ∀ᶠ x : ℝ in atTop, ∃ (a : ℕ) (h : Fin used.length),
      1/100 * (x / (p : ℝ) ^ a) ≤ (used.get h).W (x / (p : ℝ) ^ a))
    (hw : ∀ j e, WidthLE (z j e) (2*m*Q.c))
    (lo : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r in G, (D.old r).H (centerRaw K V).obj + (charge lows + n * log Q.q - n/128) ≤
        D.sheet.center (V.withFinal lows z) r + ε)
    (t : ℝ) (ht : 0 < t) :
    let b := SmallBox.make labels z Q.q m hs
    let w' (j : Fin n) (e : L) : b.W := ⟨z j e, SmallBox.covers labels z Q.q m hs j e⟩
    let a : Lane (𝓞 ℚ) L := ⟨T,b,w' 0,finalSite,d,used,good 0⟩
    let W := V ⊔ View.copy finalSite (fun e j => z j e)
    let amount := charge lows + n * log Q.q - n/128
    Costs (plus Z) (rise (K:=K) V amount) (chargeRows (ints i) V T t)
      (n * laneLoss Q.q + ((n:ℝ) + Fintype.card ι) * (roof T / t)) ∧
    Costs G (fun (_:Unit) u => (D.old u).H (centerRaw K V).obj + amount)
      (D.sheet.net Q.res W T.masks T.z t) (Fintype.card ι * (roof T/t)) ∧
    (pairedAt Z w (ints i) ρ).local_credit a t := by
  intro b w' a W amount
  have cost := SmallBox.fee labels z Q ρ d hq hs hd hm hw
  let fam (i : Fin n) := View.copy finalSite (w' i)
  have hj : View.copy finalSite (fun e i => z i e) = View.join fam := by
    ext
    simp [fam,w',funext_iff]
    exact forall_comm
  simp only [View.withFinal, View.withLows_sup] at lo
  -- First retain all exact labels. Then recover them one at a time.
  have step := collect D.sheet W lows T hlows ht
    (F:=fun u => (D.old u).H (centerRaw K V).obj + amount) lo
  have start := D.direct_rates W T.masks T.z t (A:=fun u => u.H (centerRaw K V).obj + amount) step
  -- The same tents work for every output. Use them in their given order.
  have credit := auxiliary_credit a rfl seen (pairedAt Z w (ints i) ρ) ht
  have pay := recover_all ρ V T b w' d used good (roof T/t) ht credit.1
  rw [← hj] at pay
  refine ⟨(start.trans pay).mono ?_,step,credit.2⟩
  linarith only [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg n)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
