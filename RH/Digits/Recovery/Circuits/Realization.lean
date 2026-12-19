module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Circuits.Foundation
public import RH.Digits.Recovery.Circuits.CircuitMap
public import RH.Digits.Recovery.Circuits.Spec
public import RH.Digits.Comparison.FrameExistence
public import RH.Digits.Labels.MaskConvexity
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Labels.Mask
public import RH.Digits.Labels.Read
public import RH.Digits.Comparison.Aperture
public import RH.Digits.Comparison.DigitIndex
public import RH.Digits.Recovery.Circuits.Circuit
public import RH.Digits.Recovery.Lower.Rate
import RH.Digits.Recovery.Circuits.Ops
import RH.Digits.Recovery.Geometry.Mirror
import RH.Digits.Labels.CenteredPrice
import RH.Geometry.Width.Width

/-!
# Realizing a pulse on the initial tensor

Bundle exactly the result of applying the integer pulse construction.
For pricing, pass to the pulse on the leading residues. We'll always
treat prices allowing copies of the second vector label `A` at an
arbitrary finite set `D`. High digits will take `D` empty; low digits
will take a singleton on the positive horizontal axis.

Verify that, with the mirror bound and the pulse saturation theorem,
we obtain the weighted price estimate including the toll for those copies.
-/

@[expose] public section
noncomputable section

open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes Birth Filter

variable {K : Type} [Field K]

/-! ## Realization -/

section

variable [NumberField K] (Q : DigitPrime K)

/-- A realization of the paired pulse extending the initial tensor. -/
structure Realization (p : Params Q.q) (n : ℕ) where
  T : State
  f : Hom (Initial.start p n) T
  born : Born f (n / p.B ^ 120)
  setup : Setup p T.view n (𝓞 K × 𝓞 K)
  ctrl : setup.ctrl = Initial.ctrl ∘ f
  input : setup.Y = fun l ↦ Initial.input Q l ∘ f
  fork : Fork p n T.E (𝓞 K × 𝓞 K)
  final : fork.Final setup
  narrow : Narrow (fork.raw setup.ctrl p.k) (p.k * Real.log p.B ^ 4)
  narrow_fst : BranchNarrow fork.fst (p.k * Real.log p.B ^ 4)
  narrow_snd : BranchNarrow fork.snd (p.k * Real.log p.B ^ 4)

namespace Realization

variable {Q} {n : ℕ} {p : Params Q.q} (r : Realization Q p n)

/-- Paired integer output. -/
def out : Sig n r.T.E (𝓞 K × 𝓞 K) :=
  r.fork.raw r.setup.ctrl p.k

lemma pulse : Pulse r.setup r.out :=
  ⟨_, r.final, rfl⟩

/-- Leading integer output, our digit observable. -/
def o : Sig n r.T.E (𝓞 K) :=
  lead r.out

/-- View with copies of the second vector label. -/
def star (D : Finset Plane) : View Plane r.T.E :=
  r.T.view ⊔ (Initial.extra D).comap r.f

lemma star_empty : r.star ∅ = r.T.view := by
  rw [star, Initial.extra_empty]
  change r.T.view ⊔ ⊥ = _
  rw [sup_bot_eq]

variable (D : Finset Plane)

lemma le_star : r.T.center ≤ (r.star D).center :=
  sup_le_sup le_sup_left le_rfl

/-- Setup in the residue field, leading component. -/
def reduced : Setup p (r.star D) n (ZMod Q.q) :=
  r.setup.map (Q.res.comp (RingHom.fst _ _)) (r.le_star D)

lemma reduced_pulse : Pulse (r.reduced D) (sigMap Q.res r.o) := by
  have hp := Pulse.map (V' := r.star D)
    (Q.res.comp (RingHom.fst (𝓞 K) (𝓞 K))) (r.le_star D) r.pulse
  exact hp

/-- The mirror reveal of this reduced pulse is already defined over the
initial labels; consequently its price increment can be bounded from
below using the birth comparison. -/
lemma copy_b :
    View.copy !₂[-1, 1] (Function.swap (r.reduced D).b) = Initial.reveal.comap r.f := by
  have hb : Function.swap (r.reduced D).b =
      (Reflection.Mirror.permuted ∘ Prod.fst) ∘ r.f := by
    funext e l
    change Q.res (r.setup.Y ((r.setup.ctrl e).symm l) e).1 = _
    rw [r.ctrl, r.input]
    exact Initial.res_fst _ _ _
  rw [hb]
  rfl

end Realization

end

namespace Realization

variable [NumberField K] {Q : DigitPrime K}

private lemma mirror_error (p : Params Q.q) (n : ℕ) (I : ℝ) :
    n * (Real.log Q.q * I - (p.B ^ 110)⁻¹) ≤
      n * (Real.log Q.q * (I - 5 / p.T)) - n / p.B ^ 120 := by
  have hb : 1 ≤ p.B := by linarith [p.B_ge]
  have hq := Real.log_le_sub_one_of_pos (by exact_mod_cast Q.q_pos : (0 : ℝ) < Q.q)
  have h : (Real.log Q.q * 5 + 1) / p.T ≤ (p.B ^ 110)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ p.T_pos (pow_pos p.B_pos _), one_mul,
      Params.T, show 120 = 10 + 110 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith [p.q_bound]) (le_self_pow₀ hb (by decide)))
      (pow_nonneg p.B_pos.le _)
  calc
    _ ≤ n * (Real.log Q.q * I - (Real.log Q.q * 5 + 1) / p.T) := by gcongr
    _ = _ := by unfold Params.T; ring

end Realization
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
