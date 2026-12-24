-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Schedule.DirectLinear

/-! Uniform shifts on all output sensors have a common slope. Their initial
prices are allowed to differ, so each sensor can have its own mass allowance. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampTerminal
open Activation Graded Gain Primes Panel
variable {K : Subfield ℂ} [NumberField K]
    (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open RampGeo.Split
variable (T U : Sensors (𝓞 ℚ) L)

def amount (a : T.I → ℝ) (x : ℝ) : (S ++ T).I → ℝ :=
  Sum.elim (fun _ => 0) fun j => a j + x

def rows (a : T.I → ℝ) (x : ℝ) := (S ++ T).lower (amount S T a x)

omit [Fintype L] in
theorem rows_eq (a : T.I → ℝ) (x : ℝ) :
    rows S T a x = S ++ T.lower (fun j => a j + x) := by
  unfold rows amount
  rw [Sensors.lower_append,Sensors.lower_zero]

omit [Fintype L] in
theorem rows_zero (a : T.I → ℝ) :
    rows S T a 0 = S ++ T.lower a := by
  simp [rows_eq]

omit [Fintype L] in
lemma two_rows (a : T.I → ℝ) (b : U.I → ℝ) (x : ℝ) :
    rows S (T ++ U) (Sum.elim a b) x =
      S ++ (T.lower (fun j => a j + x) ++ U.lower (fun j => b j + x)) := by
  erw [rows_eq]
  have eq : (fun j : (T ++ U).I => Sum.elim a b j + x) =
      Sum.elim (fun j => a j + x) (fun j => b j + x) := by
    funext j
    cases j <;> rfl
  erw [eq,Sensors.lower_append]

theorem mix {a b : T.I → ℝ} {θ Δ : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hd : 0 < Δ)
    (h : ∀ j, a j - b j = θ*Δ) (z : ℝ)
    (j : (pricedSectors i V (rows S T a 0) z).LiveTest) (u : Unified.Row K) :
    (1+θ)*point i V (rows S T a 0) z j u =
      point i V (rows S T b 0) z j u + θ*point i V (rows S T a Δ) z j u := by
  refine rate_mix i V (S ++ T) z (amount S T a 0) (amount S T b 0) (amount S T a Δ) ?_ j u
  rintro (k|k)
  · simp [amount]
  simp only [amount,Sum.elim_inr,add_zero,max_eq_left (ha k),max_eq_left (hb k),
    max_eq_left (add_nonneg (ha k) hd.le)]
  linarith only [h k]

/-- Removing the long rows leaves weaker short reads. Restore their
original shift by monotonicity, before making the next comparison. -/
theorem trim_long {a : T.I → ℝ} {b : U.I → ℝ} {Δ z : ℝ} (hz : 0 < z) (hd : 0 ≤ Δ)
    (cut : ∀ j x, (U.tent j).W x ≤ b j + Δ) :
    Costs (plus Z) (point i V (rows S (T ++ U) (Sum.elim a b) Δ) z)
      (point i V (S ++ T.lower a) z) 0 := by
  rw [two_rows]
  refine append_mono Z i V S hz ?_
  rintro (j|j)
  · refine .inr ⟨_,(T.lower a).has j,fun x => ?_⟩
    refine le_trans ?_ (le_max_left ..)
    change ((T.tent j).lower (a j + Δ)).W x ≤ ((T.tent j).lower (a j)).W x
    rw [Tent.W_lower,Tent.W_lower]
    exact sub_le_sub_left (max_le_max (le_add_of_nonneg_right hd) le_rfl) _
  refine .inl fun x => ?_
  change ((U.tent j).lower (b j+Δ)).W x ≤ 0
  rw [Tent.W_lower]
  exact sub_nonpos.mpr ((cut j x).trans (le_max_left ..))

theorem trim_short {a : T.I → ℝ} {P z : ℝ} (hz : 0 < z)
    (cut : ∀ j x, (T.tent j).W x ≤ a j + P) :
    Costs (plus Z) (point i V (rows S T a P) z) (point i V S z) 0 := by
  rw [rows_eq]
  refine append_le Z i V S hz ?_
  intro j x
  change ((T.tent j).lower (a j+P)).W x ≤ 0
  rw [Tent.W_lower]
  exact sub_nonpos.mpr ((cut j x).trans (le_max_left ..))

end RampTerminal
end
