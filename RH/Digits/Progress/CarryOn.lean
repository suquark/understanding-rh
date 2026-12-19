module
public import RH.Digits.Recovery.Signals.LabelClosing

import RH.Bounds.PrimePowers.Low.Frob
import RH.Digits.Labels.Baseline
import RH.Digits.Comparison.ApertureMass
import RH.Digits.Labels.CenteredPrice
import RH.Digits.Arithmetic.Box
import RH.Digits.Arithmetic.Residue
import RH.Tensor.Layout.Geometry
public import RH.Digits.Progress.InvariantOn
public import RH.Digits.Comparison.GainOn
public import RH.Digits.Addition.Carry
import all RH.Digits.Addition.Carry

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {Q : DigitPrime ℚ}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {K₀ : Type} [Field K₀]
variable {D n : ℕ} {r : ReadFrame}
variable {E ι : Type}

noncomputable section

variable {plan : Plan} {y w : Fin n → E → 𝓞 ℚ}

section
variable [Finite E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
variable (hw : ∀ i t, WidthLE (w i t) (accWidth Q plan s s.N))

/-- The spectral tables are finished before the two free shares are added. -/
private lemma pass_shares [IntegralChart ℚ]
    (hr : (ReadFrame.atDepth s.N).Good)
    (anchor : ∀ i u, u ∈ (ReadFrame.atDepth s.N).anchors → V.Has u (y i))
    (delta : middle (Q:=Q) s V a (w-y)) (b : Resolution) :
    Activation.High.JointWidth s (DigitLabels.sites V s.N (horizontal hw))
      (b.sensors (fun i => (a i).comap Prod.fst))
      (fun i => y i ∘ Prod.fst) (b.η^2/2) := by
  have hclose : V.comap Prod.fst ≤ (DigitLabels.sites V s.N (horizontal hw)).center :=
    le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  refine ⟨half_pos (pow_pos b.pos 2),?_⟩
  intro hist T v hv ε he
  -- The final system already supplies the projected readings for every digit.
  obtain ⟨Y,U,e,path,sm⟩ := delta b v hv Prod.fst
    ((T.map v.toWhole).bose (DigitLabels.sites V s.N (horizontal hw))) hclose (by
      rintro ⟨i,j⟩
      exact Activation.Sensors.Has.root_at (S:=T) (t:=(b.sensors a).tent ⟨i,j⟩) _ (v:=v) (z := (b.sensors a).z ⟨i,j⟩ ∘ Prod.fst) (by
        exact Activation.High.install_has_old _ _ hist ⟨⟨i,j⟩,rfl,rfl⟩)) ε he
  let φ : 𝓞 ℚ →+* v.whole := v.toWhole
  let z : Fin n → Extended Q s E n → v.whole := fun i => φ ∘ y i ∘ Prod.fst
  let f : Fin n → Fin 3 → Extended Q s E n → v.whole := fun i j => φ ∘ pieces hw i j
  have hz : ∀ i a, a ∈ (ReadFrame.atDepth s.N).anchors → (DigitLabels.sites V s.N (horizontal hw)).center.Holds a (z i) := by
    intro i a ha
    exact .actual fun _ _ e => congrArg φ (anchor i _ ha e.1.1.1.1)
  have parts : ∀ i j a, a ∈ (ReadFrame.atDepth s.N).shares j → (DigitLabels.sites V s.N (horizontal hw)).center.Holds a (f i j) := by
    intro i j a ha
    refine .actual fun x x' he => ?_
    apply congrArg φ
    have site := ((DigitLabels.share_entry s.N j a).mpr ha).symm
    fin_cases j
    · have ez := site.trans (DigitLabels.share_axis s.N)
      exact congrArg (fun c => (c i).val) (he.1.2 ez)
    · exact congrArg (fun u => Q.rep s.N (u i)) (he.1.1.1.2 site)
    · exact congrArg (fun u => Q.rep s.N (u i)) (he.1.1.2 site)
  have hyp : (fun i => ((v.toWhole ∘ (w-y) i) ∘
      (Prod.fst : Extended Q s E n → E))) =
      fun i => (∑ j, f i j) - z i := by
    funext i x
    change φ ((w i ∘ Prod.fst) x - y i x.1) = _
    rw [exact_accumulator hw i]
    simp only [f,z,Pi.sub_apply,Finset.sum_apply,Function.comp_apply,map_sub,map_sum]
  have inst : ∀ i, ∃ g, U.Tag v.resPrime.val s.m
      (Signal.C ((∑ j, f i j) - z i)) g ∧
      ∀ w ∈ Activation.Plan.narrow (strip (Q:=Q) s v (b.η^2/2)), Activation.Plan.aim w ≤ g w := by
    intro i
    rw [← congrFun hyp i]
    exact sm i
  have out := Activation.Plan.finish hr (fun _ hw => hw.1) z f hz parts path.embeds.label inst
  refine ⟨Y,U,e,path,fun i => ?_⟩
  obtain ⟨q,hq,hgt⟩ := out i
  exact ⟨q,hq,fun x hx ha y hy hd => hgt y ⟨hy,x,hx,ha,hd⟩⟩

end

/-- The program stores the exact integer in each lane. -/
private theorem same_horizontal (hw : ∀ i t, WidthLE (w i t) (accWidth Q plan s s.N))
    (u v : Extended Q s E n) :
    DigitLabels.left (fun i a => Rat.integerIndex (w i a))
      (fun b => Rat.integerIndex (Q.rep s.N b)) u =
    DigitLabels.left (fun i a => Rat.integerIndex (w i a))
      (fun b => Rat.integerIndex (Q.rep s.N b)) v ↔ horizontal hw u = horizontal hw v := by
  have he (z : Extended Q s E n) (i : Fin n) :
      DigitLabels.left (fun i a => Rat.integerIndex (w i a))
        (fun b => Rat.integerIndex (Q.rep s.N b)) z i =
        Rat.integerIndex (horizontal hw z i).val := by
    rw [DigitLabels.left, horizontal, map_sub, map_add]
  rw [funext_iff, funext_iff (f:=horizontal hw u)]
  exact forall_congr' fun i => by
    rw [he, he, Rat.integerIndex.injective.eq_iff, Subtype.val_inj]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
