module
public import RH.Coefficients.Local.KSource
public import RH.Prices.Places.Profiles.OffsetStart
public import RH.Geometry.Sharing.Models.PaperLaw
public import RH.Prices.Places.Profiles.OffsetThermal
public import RH.Prices.Places.Sensors.SectorThermal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness Activation Graded Gain Primes Run Bose.Paper Panel Window
variable {K : Subfield ℂ} [NumberField K]
variable {B : Type} [Field B] {Ω : Type*} {G : Filter Ω} {v : FinPlace ℚ}
  {L : Type} [Fintype L]

variable [PrimeBase K] (Z : Kit K) (i : ℚ →+* K)

/-- Choose the plan before the temperature. Read both temperatures on the
same rational family, and compare the readings on its original rows. -/
theorem direct_hot (V : View Plane L) :
  ∀ (s : Finset Nat.Primes) (p : s) {c : ℝ}, 0 < c →
    ∀ {a : ℚ}, 0 < a →
    ∀ (S T : Sensors (𝓞 ℚ) L) (B : T.I → TagRequest)
      (Y : T.I → Tent) (d : T.I → ℝ),
      (∀ v : FinPlace ℚ, v.resPrime = p.val → Tagged V S v T.z B a) →
      (∀ j, (T.tent j).ValidCut (d j)) →
      (∀ j, Covered p.val c (T.tent j) (Y j) (B j)) →
      ∀ᶠ z : ℝ in atTop,
        Costs (Probe.series Z) (fun r => localRate i V (S ++ T) s z (c/z) r p)
          (fun j u => point i V (S ++ { T with tent := Y }) z j u.2) (2 * (a:ℝ)) := by
  intro s p c cp a ha S T B Y d tagged cut cv
  let v : FinPlace ℚ := ⟨p.val, fun x => ⟨x, Rat.cast_id _⟩⟩
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  let D : LocalData v.whole K v.resPrime.val := ⟨c,cp,i.comp v.whole.subtype⟩
  obtain ⟨X,U,e,path,tags⟩ := tagged v rfl
  let : Finite X := path.finite
  obtain ⟨q⟩ := fixed_plans D U T Y B d tags cut cv
  have pos : 0 < (a:ℝ) := by exact_mod_cast ha
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop ((D.c * LocalData.account q / (a:ℝ))^2)] with t ht ready
  intro r ε he
  let A := original i V (S ++ T) t r
  let b := A.localAt s (D.c/t) p
  have align : b.val.resPrime = v.resPrime := rfl
  let book := Probe.varying Z (Probe.iso K) b
  let hv := b.val.isNonarchimedean
  have hp : 0 < D.c / t := div_pos D.pos ht
  let hot := Heat.family hv hp book
  have hv' : IsNonarchimedean (Heat.av hv hp) := Heat.ultra hv hp
  let cold := Heat.family hv' (D.fits ht).1 hot
  have h := Source.scalar i b.val align (RingHom.id K) D rfl hv (fun _ => rfl) ht
  have hc : IsNonarchimedean (Heat.av hv' (D.fits ht).1) := Heat.ultra hv' (D.fits ht).1
  have cover : hot.Covers cold (D.fraction t) := by
    intro X _ M T nz c' g δ hd
    exact Heat.transfer hv' (D.fits ht).1 hot M T nz (c:=c') g (D.fits ht).2.1 hd
  let F := (hot.readout D.φ t h.ultra (L:=L)).plain
  let C := (cold.readout D.φ t hc (L:=L)).plain
  have lo : Lower F t := finite_lower hot D.φ h.ultra h.integral ht L
  have back : Returns Z i C Prod.snd (Probe.forget Z) t := by
    refine returns_family Z i b.val (RingHom.id K) D cold hc Prod.snd (Probe.forget Z) t rfl
      (Source.integral i b.val align) ?_
    intro X _ M T nz g δ hd
    exact Probe.returns Z b hp (D.fits ht).1 hv' M T nz g hd
  have start := Probe.start Z i V (S ++ T) v s p t (D.c/t) r hp
  have mid := middle_of_fixed D U T Y Z i Prod.snd (Probe.forget Z) q
    hot cold h hc cover back pos ready
  let rate := fun (_ : Unit) u => localRate i V (S ++ T) s t (c/t) r p u
  have cmp := path_balance Z i V S T v t {T with tent := Y}
    Prod.snd (Probe.forget Z) F U (A:=showRows (Probe.series Z) rate) path ht lo
    (upper Z (i.comp v.whole.subtype) t ht L) start mid
  rw [← two_mul] at cmp
  exact (toCosts.mp cmp) () ε he

end Certified.RationalRead.LocalBound.FiniteDemand
end
