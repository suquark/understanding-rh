module
public import RH.Coefficients.Wires.FireWire
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

attribute [local implicit_reducible] empty model
variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) {t : ℝ}

include hnv in
theorem fire_model_wire (ht : 0 < t) (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => (1 : R))).fire P j₀ t 1 =
      value G (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖)))) := by
  let T : Bose R Unit Unit := model (fun _ => r) (fun _ : Unit => a) (fun _ _ => 1)
  rw [← oldGrid_fire]
  refine Graded.heat_value P hnv (I := Unit) (T.grid j₀ t) () () ?_
    (div_neg_of_neg_of_pos (sub_neg.mpr h) ht) ?_
  · intro l d
    have htap : T.tap () = Signal.var () := by simp [T, model, Signal.lin]
    change MvPowerSeries.coeff d.1 (plainSeries j₀ l (T.powers d.2)) = _
    rw [Finsupp.unique_single d.2, powers_single, htap, map_pow, plainSeries_var,
      MvPowerSeries.coeff_X_pow]
    simp [Finsupp.ext_iff, Unique.forall_iff]
  · intro d hd
    simp [grid, score, T, model, Finsupp.sum_fintype, hd]
    ring

theorem fire_nonneg [Finite X] [Finite L] [Nonempty L] (T : Bose R L X) :
    0 ≤ T.fire P j₀ t 1 := by
  rw [← oldGrid_fire]
  let a := T.grid j₀ t
  let l : L := Classical.ofNonempty
  let y : Word 1 (0 : Deg X T.I) := ⟨fun _ => 0, by simp⟩
  let z : (Fin 1 → L) × Word 1 (0 : Deg X T.I) := (fun _ => l,y)
  have he : a.sector 1 0 z = 1 := by simp [a, z, y, sector, grid, plain, powers]
  have hd : a.sector 1 0 ≠ 0 := fun e => one_ne_zero (he.symm.trans (congrFun e z))
  let V := a.sectorView 1 0
  let x := V.encode z
  let U := V.expand (a.sector 1 0)
  have eq : U x = 1 := ((a.sectorView_separates ..).expand_encode _ z).trans he
  have nz : U ≠ 0 := fun e => one_ne_zero (eq.symm.trans (congrFun e x))
  let M := Layout.subsingle Plane Unit
  have h : M.Local V.layout (fun _ => x) := fun j _ _ _ => V.layout.refl j x
  change value G 0 ≤ showRows G (P.grade a)
  exact Costs.of_le (fun _ => ⟨⟨⟨1,0⟩,one_pos,hd⟩,by
    filter_upwards [P.laws.pull U h,P.laws.scalar _ (show U x ≠ 0 by simp [eq])] with u b e
    rw [PriceDescent.read_of _ (Function.ne_iff.mpr ⟨(),show U x ≠ 0 by simp [eq]⟩),
      PriceDescent.read_of _ nz,WithBot.coe_le_coe] at b
    change P.val u (PriceDescent.scalar Plane (show U x ≠ 0 by simp [eq])) ≤ _ at b
    rw [e] at b
    simp only [eq,map_one,Real.log_one] at b
    simpa [PriceDescent.Window.Family.grade,V,U] using
      (show 0 ≤ P.real V.layout U u by rwa [P.on_live _ U nz])⟩)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
