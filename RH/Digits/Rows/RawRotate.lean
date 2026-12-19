module
public import RH.Digits.Rows.RawUnit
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
variable {F ι' : Type} [Fintype ι'] (u : E ≃ F) (h : ι' ≃ ι)

omit [Finite E] [Nonempty E] in
private theorem low_equiv (h : ι' ≃ ι) (a : ι → Low Q E) (V : View Plane E) :
    V.withLows (a ∘ h) = V.withLows a ∧ charge (a ∘ h) = charge a := by
  constructor
  · ext p x y
    rw [View.rel_withLows,View.rel_withLows]
    apply and_congr_right'
    constructor
    · intro t i
      obtain ⟨j,rfl⟩ := h.surjective i
      exact t j
    · exact fun t i => t (h i)
  · exact Equiv.sum_comp h (fun i => (a i).charge)

omit [NumberField K] in
theorem of_reindexed (j : RowJob F ι' n) {o : Fin n → E → 𝓞 ℚ}
    (matchRows : (j.pull u).Matches s.L V (a ∘ h) y)
    (digit : FiniteDigit Q D d V a o y J)
    (cheap : Direct.WindowCost.extraCost Z J V (n * (4 / d.R)))
    (canRead : ReadStep Q J) (fee : DigitFee d n J) :
    Covers Z Q D d J (Addend.mk F ι' j) := by
  let : Finite F := Finite.of_equiv E u
  let : Nonempty F := Nonempty.map u inferInstance
  refine ⟨inferInstance,inferInstance,inferInstance, V.comap u.symm,
    fun i => (a (h i)).comap u.symm, fun i => y i ∘ u.symm, reverse_rows u j matchRows,
    ?_,?_,fun i x => digit.height i _,?_,?_⟩
  · have ready : LowOK V n (a ∘ h) ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (100*D)) := by
      refine ⟨fun i => digit.low.holds (h i), ?_, ?_, fun i => digit.low.v_le (h i),
        fun i => digit.low.inv_s_le (h i),fun i => digit.low.card_S_le (h i)⟩
      · exact (Equiv.sum_comp h (fun i => (a i).budget)).le.trans digit.low.budget
      · rw [Fintype.card_congr h]
        exact digit.low.card
    exact ready.pull (show V.comap u.symm ≤ (V.comap u.symm).center from le_sup_left)
  · intro _ r v hv
    exact Activation.Plan.pull (Activation.LowSensors.from_finite digit r v hv)
      (J:=r.sensors (fun i => (a (h i)).comap u.symm)) u.symm le_sup_left
      (by
        rintro ⟨i,j⟩
        obtain ⟨i,rfl⟩ := h.surjective i
        exact ⟨⟨i,j⟩,rfl,rfl⟩)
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
    obtain ⟨copies,charge_eq⟩ := low_equiv h a V
    change _ + (_ + (_ + charge (fun i => ((a ∘ h) i).comap u.symm) -
      J.center ((V.comap u.symm).withLows (fun i => ((a ∘ h) i).comap u.symm)) v)) ≤
      J.maskCost (W.prod ((V.comap u.symm).withLows (fun i => ((a ∘ h) i).comap u.symm))) _ _ v + _
    rw [charge_comap,← View.comap_withLows,copies,charge_eq,lv,rv]
    exact price.trans (add_le_add_left val.symm.le _)

end Addend
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
