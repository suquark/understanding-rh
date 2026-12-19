module
public import RH.Digits.Recovery.Signals.LabelFresh
public import RH.Digits.Recovery.Low.LowPoints
public import RH.Bounds.PrimePowers.Low.GridSensor
public import RH.Digits.Comparison.FrameExistence
public import RH.Digits.Labels.MaskConvexity

public import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Corrections.Geometry.Motion
public import RH.Digits.Addition.Invariant

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
open Primes NumberField
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
    {E ι F κ : Type} [Fintype ι] [Fintype κ] {V : View Plane E} {W : View Plane F}
    {a : ι → Low Q E} {b : κ → Low Q F} {n : ℕ}

/-- All geometric and number field choices are made after fixing the digits. -/
def middle (s : Scale Q.q sa) (V : View Plane E)
    (a : ι → Low Q E) (z : Fin n → E → 𝓞 K) : Prop :=
  ∀ [IntegralChart K] (r : Resolution) (v : FinPlace K),
    s.m < v.resPrime.val →
    Plan V (r.sensors a) v.toWhole v.resPrime.val s.m
      (Plan.narrow (strip (Q:=Q) s v (r.η^2/2))) Plan.aim (fun i => v.toWhole ∘ z i)

lemma base (y : Fin n → E → 𝓞 K) : middle (Q:=Q) s V a (y-y) := by
  intro _ r v hv M X _ c T _ _ ε hε
  refine ⟨_,_,_,Bose.Path.refl _ hε.le,fun i => ⟨Pair.pl ⟨axis,0⟩,?_,?_⟩⟩
  · have he : v.toWhole ∘ (y-y) i = 0 := by
      funext j
      simp
    dsimp only
    rw [he]
    change T.Tag _ _ (Signal.C (0 : M → v.whole)) _
    rw [map_zero]
    exact .zero
  rintro w ⟨⟨hw,_⟩,_⟩
  rw [Plan.aim,Pair.pl_apply,Pair.mk_apply,axis_inner,add_zero]
  linarith

lemma combine (previous : ℕ) {w y : Fin n → E → 𝓞 K} {z : Fin n → F → 𝓞 K}
    (hx : middle (Q:=Q) s V a (w-y)) (hy : middle (Q:=Q) s W b z) :
    middle (Q:=Q) s (V.prod W)
      (Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd))
      ((fun i t => w i t.1 + z i t.2) - (fun i => y i ∘ Prod.fst)) := by
  intro _ r v hv
  let u : ι ⊕ κ → Low Q (E × F) :=
    Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd)
  have hl : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hr : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  have l : Plan (V.prod W) (r.sensors u) v.toWhole v.resPrime.val s.m
      (Plan.narrow (strip (Q:=Q) s v (r.η^2/2))) Plan.aim
      (fun i => v.toWhole ∘ (w-y) i ∘ Prod.fst) :=
    Activation.Plan.pull (hx r v hv) (J:=r.sensors u) Prod.fst
    hl (by
      rintro ⟨i,j⟩
      exact ⟨⟨.inl i,j⟩,rfl,rfl⟩)
  have t : Plan (V.prod W) (r.sensors u) v.toWhole v.resPrime.val s.m
      (Plan.narrow (strip (Q:=Q) s v (r.η^2/2))) Plan.aim
      (fun i => v.toWhole ∘ z i ∘ Prod.snd) :=
    Activation.Plan.pull (hy r v hv) (J:=r.sensors u) Prod.snd
    hr (by
      rintro ⟨i,j⟩
      exact ⟨⟨.inr i,j⟩,rfl,rfl⟩)
  have eq : (fun i => v.toWhole ∘
      (((fun i (t : E × F) => w i t.1 + z i t.2) - (fun i => y i ∘ Prod.fst) : Fin n → E × F → 𝓞 K) i)) =
      (fun i => v.toWhole ∘ (w-y) i ∘ Prod.fst) +
      (fun i => v.toWhole ∘ z i ∘ Prod.snd) := by
    funext i x
    simp [add_sub_right_comm]
  rw [eq]
  intro M X _ c T
  exact Activation.Plan.add previous l t c T

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
