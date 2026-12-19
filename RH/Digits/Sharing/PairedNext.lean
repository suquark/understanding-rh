module
public import RH.Digits.Labels.ResidueRows
public import RH.Digits.Sharing.PairedCollect
public import RH.Bounds.Cold.PairedTables
import all RH.Digits.Comparison.FrameExistence
import RH.Digits.Addition.Successor
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open PriceDescent.Window
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
variable {Ω : Type*} {μ : Filter Ω}
open NumberField Primes Real Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {J : Ice μ (ZMod Q.q)}
variable {D : ℕ} {d : Digit s}

variable {E F : Type} {n : ℕ}

section
variable [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable {W : View Plane F}
variable {o z : Fin n → F → 𝓞 K}

/-- Lower bound at the next depth. -/
theorem read_one_paired
    {L : Ω → ℝ} (hs : J.balance Q d W o L (n * (4 / d.R)))
    (hp : ∀ i, W.Knows Q.q (fun t => Q.red (d.j + 1) (z i t - Q.step d.j * o i t)) (fun P => max (P 0) 0))
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    ∀ᶠ a in μ, J.maskCost V (residue Q d.j w) (ReadFrame.atDepth s.N).shares a + (n * (apertureMass * log Q.q - d.τ * penalty Q) + (L a - J.center W a)) ≤
      J.maskCost (V.prod W)
        (residue Q (d.j + 1) (fun i s => w i s.1 + z i s.2)) (ReadFrame.atDepth s.N).shares a +
        1/((s.N^2:ℕ):ℝ) := by
  let x := residue Q (d.j + 1) (fun i (s : E × F) => w i s.1 + Q.step d.j * o i s.2)
  let y := residue Q (d.j + 1) (fun i (s : E × F) => w i s.1 + z i s.2)
  have diff : (V.prod W).Knows Q.q (y - x) (fun P => max (P 0) 0) := by
    apply View.Knows.pi
    intro i
    have hi := hp i
    have hprod : W.comap Prod.snd ≤ (V.prod W).center :=
      le_sup_right.trans le_sup_left
    apply (hi.comap_of_le _ hprod).congr
    intro t
    simp only [x, y, Function.comp_apply, Pi.sub_apply, residue, ← map_sub, add_sub_add_left_eq_sub]
  filter_upwards [collect_each_paired hs V w,
      diff.predecessor_paired J (ReadFrame.atDepth s.N).shares 0 rfl (s.N^2)
        (pow_pos (s.m_pos.trans_le s.m_le_N) _)] with a h b
  exact h.trans b

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
