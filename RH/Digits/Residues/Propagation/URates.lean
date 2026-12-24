-- Modified for the binary proof. See NOTICE.
module
public import RH.Geometry.Reflection.Probes.Batch
public import RH.Geometry.Reflection.Probes.Implementation
public import RH.Digits.Labels.CenteredPrice
public import RH.Digits.Labels.Holds
public import RH.Bounds.Lower.DemandNil
public import RH.Bounds.PrimePowers.Readout.Join
public import RH.Coefficients.Wires.FireLaw
public import RH.Bounds.PrimePowers.Balance.SectorPull
public import RH.Bounds.PrimePowers.Balance.SectorDominance
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}

def meter (t : ℝ) (E : Type) [Finite E] : Readout G (ZMod q) E :=
  (J.toFamily.readout (RingHom.id (ZMod q)) t (trivAV_ultra _))

def base (T : View Plane E) := showRows G (fun _ : Unit => J.center T)

def count {α : Type} [Finite α] (T : View Plane E)
    (M : α → Mask) (z : α → E → ZMod q) (t : ℝ) :=
  measured (meter J t E) (Bose.empty (ZMod q) T) M (fun i => Signal.C (z i)) t

/-- On each row, compare with the price of the given central table and
its finite reads on that very row. The right side includes the central table. -/
def bound (T : View Plane E) (X : Batch q E) (c : Ω → ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃α : Type⦄ [Finite α] (m : α → Mask)
      (x : α → E → ZMod q) (f : α → PL) ⦃δ : ℝ⦄, 0 < δ →
    (∀ i, (x i,f i) ∈ X) → (∀ i P, (m i).profile P ≤ f i P - δ) →
    count J T m x t ≤ showRows G (fun _ : Unit => c)

lemma downward (ht : 0 < t) : Lower (meter J t E) t :=
  finite_lower J.toFamily (RingHom.id _) (trivAV_ultra _) J.calibrated (fun _ => trivAV_le_one _) ht E

lemma free (ht : 0 < t) : Free (meter J t E) t :=
  finite_free J.toFamily (RingHom.id _) (trivAV_ultra _) J.calibrated (fun _ => trivAV_le_one _) ht E

theorem upper {X : Type} [Finite X] (T : Bose (ZMod q) E X) (A : Mask)
    {z : Signal (ZMod q) E X} {f : PL} (r : T.Read z f)
    (gap : A.profile 0 < f 0) (ht : 0 < t) :
    (meter J t E).run (T.mask A z) ≤ (meter J t E).run T +
      value G (A.dummy t) + value G (quote t (A.profile - f)⁺) := by
  exact finite_upper J.toFamily (RingHom.id _)
    (trivAV_ultra _) J.calibrated (fun _ => trivAV_le_one _) ht T A r gap
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
