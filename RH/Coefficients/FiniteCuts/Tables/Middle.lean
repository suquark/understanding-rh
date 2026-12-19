module
public import RH.Coefficients.FiniteCuts.Tables.EarlyTable
public import RH.Coefficients.FiniteCuts.Tables.PieceData
public import RH.Digits.Progress.InvariantOn

/-! The input data for either digit are fixed before choosing a chart, a
resolution or a place. Use the original condition on the middle strip. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose Primes NumberField
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open Activation Activation.LowSensors Resonance

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {E : Type} {V : View Plane E} {sa : ScaleParams} {s : Scale Q.q sa}
    {n : ℕ} {τ : Type} [Fintype τ] {a : τ → Low Q E}

theorem grid_depth (r : Resolution) (a : τ → Low Q E) :
    ∀ i, ∃ C, 1 ≤ C ∧ Depth (r.sensors a) (a i) (r.η ^ 2) C := by
  intro i
  refine ⟨1,le_rfl,?_⟩
  intro x hx y hy hd
  simpa only [one_mul] using r.covers_near a i x hx y hy hd

open OAI.NumberTheory.Transcendence.Arith (FinPlace)

/-- The fixed low rows suffice for one lane on the strip, at every tested place. -/
def onStrip {ι : Type} (s : Scale Q.q sa) (a : ι → Low Q E) (rows : RowSet E (𝓞 K))
    (y : E → 𝓞 K) : Prop :=
  ∀ [Fintype E] [Encodable E] (S : Sensors (𝓞 K) E) (v : FinPlace K) (ℓ ρ : ℝ),
    (∀ i, ∃ C, 1 ≤ C ∧ Depth S (a i) ρ C) → s.m < v.resPrime.val →
    ℓ ∈ s.core.carrier → readAt S rows v ℓ ρ s.m s.m y horizonᶜ

lemma PieceData.strip {ι : Type} [Fintype ι] {p : Clock.Params} {rows : RowSet E (𝓞 K)}
    (b : PieceData Q p a rows s.core ι) (hm : p.m = s.m) :
    onStrip s a rows b.value := by
  intro _ _ S v ℓ ρ depth hv mem
  have hq : Q.q ≤ s.m := by
    rw [s.m_pow]
    simpa using Nat.pow_le_pow_right Q.prime_q.pos (show 1 ≤ s.u from s.u_pos)
  rw [← hm]
  exact b.on_strip depth (hq.trans_lt hv) mem

variable [Fintype E] [Encodable E]

theorem late_middle {κ : Type} [Fintype κ] {rows : RowSet E (𝓞 K)}
    (x : κ → Sig n E (𝓞 K)) (π : κ → E → Equiv.Perm (Fin n))
    (controls : ∀ i, permRows rows (π i))
    (onLane : ∀ i j, onStrip s a rows (x i j))
    (valid : ∀ b ∈ rows, V.center.Holds b.1 b.2) :
    middle (Q:=Q) s V a (fun j => ∑ i, Resonance.scramble (π i) (x i) j) := by
  intro _ r v hv
  refine inside_grid_finite (ys:=fun j => ∑ i, Resonance.scramble (π i) (x i) j)
    (pow_pos r.pos 2) valid ?_
  intro j ℓ hℓ
  change readAt (r.sensors a) rows v ℓ (r.η^2) s.m s.m
    (∑ i, Resonance.scramble (π i) (x i) j) _
  exact readAt.sum fun i _ => FiniteCuts.scramble (controls i) (x i)
    (fun k => onLane i k _ _ _ _ (grid_depth r a) hv hℓ) j

theorem early_middle {p : Params Q.q}
    {setup : Setup p V n (𝓞 K × 𝓞 K)} {o : Sig n E (𝓞 K × 𝓞 K)}
    (pulse : Pulse setup o) (factor : 𝓞 K) (h : Early.Input setup s) :
    middle (Q:=Q) s V h.lows (fun j => factor • full o j) := by
  intro _ r v _
  exact Early.early_plan pulse factor h (grid_depth r h.lows) (pow_pos r.pos 2) v



end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
