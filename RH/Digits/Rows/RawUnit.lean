module
public import RH.Digits.Progress.DemandPairSchedule
public import RH.Digits.Rows.RowFold
public import RH.Digits.Recovery.Low.TurnLow
public import RH.Bounds.Demand.DemandSeats
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes Activation.LowSensors Observation
open PriceDescent.Window Thermal.Witness Resonance
variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K]
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}
  {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E}
  {a : ι → Low Q E} {y w : Fin n → E → 𝓞 ℚ}

variable {Z : Kit K} {d : Digit s}

namespace Addend
/-- The same increment supplies the lower estimate and the low sensors
needed for the upper estimate. -/
def Covers (Z : Kit K) (Q : DigitPrime ℚ) (D : ℕ) {s : Scale Q.q sa} (d : Digit s)
    (J : Ice G (ZMod Q.q)) (g : Addend n) : Prop :=
  ∃ (_ : Finite g.E) (_ : Nonempty g.E) (_ : Fintype g.I)
      (W : View Plane g.E) (b : g.I → Low Q g.E) (z : Fin n → g.E → 𝓞 ℚ),
    g.job.Matches s.L W b z ∧
    LowOK W n b ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (100*D)) ∧
    Activation.LowSensors.middle (Q:=Q) s W b z ∧
    (∀ i e, WidthLE (z i e) (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * Real.log d.R ^ D)) ∧
    Direct.WindowCost.extraCost Z J W (n * (4 / d.R)) ∧
    (∀ {E : Type} [Finite E] [Nonempty E] (V : View Plane E) (w : Fin n → E → 𝓞 ℚ),
      ∀ᶠ u in G, J.maskCost V (residue Q d.j w) (ReadFrame.atDepth s.N).shares u +
        (n * (apertureMass * log Q.q - d.τ * penalty Q) +
          (J.center W u + charge b - J.center (W.withLows b) u)) ≤
        J.maskCost (V.prod (W.withLows b))
          (residue Q (d.j + 1) (fun i s => w i s.1 + z i s.2)) (ReadFrame.atDepth s.N).shares u +
          1/((s.N^2:ℕ):ℝ))

variable {F : Type} (u : E ≃ F)

omit [Finite E] [Nonempty E] [Fintype ι] in
theorem reverse_rows (j : RowJob F ι n) (matchRows : (j.pull u).Matches s.L V a y) :
    j.Matches s.L (V.comap u.symm) (fun i => (a i).comap u.symm)
      (fun i => y i ∘ u.symm) := by
  refine ⟨?_,matchRows.hull,matchRows.height,matchRows.digits,?_,?_,?_⟩
  · intro z x y
    have h := matchRows.listed z (u.symm x) (u.symm y)
    change (∀ c ∈ j.data.cols.map (DigitLabels.Column.pull u), _ → _) ↔ _ at h
    simpa only [View.rel_comap,RowJob.asBook,List.forall_mem_map,DigitLabels.Column.pull,
                Function.comp_apply,Equiv.apply_symm_apply] using h
  · intro i x
    have h := matchRows.low i (u.symm x)
    change j.signal i (u (u.symm x)) = _ at h
    rwa [Equiv.apply_symm_apply] at h
  · intro i x
    have h := matchRows.high i (u.symm x)
    change j.add i (u (u.symm x)) = _ at h
    rwa [Equiv.apply_symm_apply] at h
  · intro i x
    have h := matchRows.high i (u.symm x)
    change j.add i (u (u.symm x)) = _ at h
    rwa [Equiv.apply_symm_apply] at h

omit [NumberField K] in
theorem of_matched (j : RowJob F ι n) {o : Fin n → E → 𝓞 ℚ}
    (matchRows : (j.pull u).Matches s.L V a y)
    (digit : FiniteDigit Q D d V a o y J)
    (cheap : Direct.WindowCost.extraCost Z J V (n * (4 / d.R)))
    (canRead : ReadStep Q J) (fee : DigitFee d n J) :
    Covers Z Q D d J (Addend.mk F ι j) := by
  let : Finite F := Finite.of_equiv E u
  let : Nonempty F := Nonempty.map u inferInstance
  refine ⟨inferInstance,inferInstance,inferInstance, V.comap u.symm,
    fun i => (a i).comap u.symm, fun i => y i ∘ u.symm, reverse_rows u j matchRows,
    digit.low.pull (show V.comap u.symm ≤ (V.comap u.symm).center from le_sup_left),
    ?_,fun i x => digit.height i _,?_,?_⟩
  · intro _ r v hv
    exact Activation.Plan.pull (Activation.LowSensors.from_finite digit r v hv)
      (J:=r.sensors (fun i => (a i).comap u.symm)) u.symm le_sup_left
      (by rintro ⟨i,j⟩; exact ⟨⟨i,j⟩,rfl,rfl⟩)
  · intro ε hε
    filter_upwards [cheap ε hε, tendsto_fst.eventually (Direct.pull (Certified.Watch.Direct.trial_table Z) V u.symm),
      tendsto_snd.eventually (J.center_comap V u.symm u.symm.surjective)] with x old lt eq
    exact lt.trans (by rw [eq]; exact old)
  · intro E' hE he W c
    let f := Prod.map (id : E' → E') u.symm
    have surj : Function.Surjective f := fun t => ⟨(t.1,u t.2),by simp [f]⟩
    let x := residue Q (d.j+1) (fun i (t : E' × E) => c i t.1 + y i t.2)
    filter_upwards [canRead (digit.balance fee) digit.peel W c,
        J.center_comap V u.symm u.symm.surjective,
        J.center_comap (V.withLows a) u.symm u.symm.surjective,
        J.maskCost_comap (W.prod (V.withLows a)) x (ReadFrame.atDepth s.N).shares f surj]
        with v price lv rv val
    rw [charge_comap,← View.comap_withLows,lv,rv]
    exact price.trans (add_le_add_left val.symm.le _)

end Addend
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
