import RH.Digits.Residues.Propagation.UEmpty
import RH.Digits.Increments.WholeShareDepth
import RH.Digits.Residues.Propagation.DemandRowCompletion
import RH.Bounds.Cold.IceMany
import RH.Digits.Residues.Propagation.UConvex

/-! At the paid endpoint, install the masks before forgetting the extra
observation. Both endpoints then have precisely the original label data. -/

noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Probes
open Filter Bose.Paper
open scoped Classical RealInnerProductSpace
namespace UniformDigits.Whole.Endpoint

variable {Ω : Type*} {G : Filter Ω} {E : Type} [Finite E] [Nonempty E] {n : ℕ}
    {J : Ice G (ZMod 2)} {V : View Plane E}
    {Y z b : E → Fin n → ZMod 2} {xProfile wave paidDepth yWall : PL}
    {γ plus C : ℝ}

theorem interpolate
    (cert : BinaryDepth.Certificates V Y z b xProfile wave paidDepth γ plus)
    (hγ : 0 < γ) (hγp : γ < plus) (hp : plus < 1)
    (hx : xProfile 0 ≤ yWall 0)
    (hY : ∀ W : View Plane E, V ≤ W → ∀ i, (paperDepth W ∅).Has
      ((paperDepth W ∅).ι (fun e => Y e i)) yWall)
    (hw : ∀ P : Plane, wave P ≤ max (P 0) 0)
    (start : ArcCost.Allowance (fun P => max (xProfile P - yWall P) 0) C) :
    let r := (plus-γ)/(1-γ)
    Rows.bound J V
      (singleBand Y xProfile ∪ singleBand z (plus • wave))
      (fun u => (1-r)*(J.center V u + n*C) +
        r*(J.center (V ⊔ View.copy axis z) u + n*C)) := by
  let X := singleBand Y xProfile
  let O (v : ℝ) := singleBand z (v • wave)
  have hX : X.Finite := singleBand_finite _ _
  have pair (W : View Plane E) (h : V ≤ W) (v : ℝ)
      (hz : ∀ i, (paperDepth W X).Has ((paperDepth W X).ι (fun e => z e i)) (v • wave : PL)) :
      Rows.bound J W (X ∪ O v) (fun u => J.center W u + n*C) := by
    have base : Rows.bound J W X (fun u => J.center W u + n*C) := by
      simpa only [Set.empty_union,Nat.card_fin] using
        Rows.extend_band Set.finite_empty Y hx (hY W h) start (Rows.null J)
    have zero : ArcCost.Allowance
        (fun P => max ((v • wave : PL) P - (v • wave : PL) P) 0) 0 := by
      simpa only [sub_self,max_self] using ArcCost.Allowance.zero
    simpa using Rows.extend_band (g:=v • wave) hX z le_rfl hz zero base
  have first := pair V le_rfl γ cert.free
  have last := pair (V ⊔ View.copy axis z) le_sup_left 1 (by
    intro i
    have hz : (V ⊔ View.copy axis z).center.Holds axis (fun e => z e i) :=
      .actual fun _ _ h => congrFun (h.1.2 rfl) i
    rw [one_smul]
    exact ⟨0,Rule.mono (Rule.sup (Rule.holds hz) (Rule.base _))
      (fun P => by rw [axis_inner]; exact hw P)⟩)
  let r := (plus-γ)/(1-γ)
  have dt := sub_pos.mpr (hγp.trans hp)
  have hr : 0 ≤ r := (div_pos (sub_pos.mpr hγp) dt).le
  have hl : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one dt).mpr (sub_le_sub_right hp.le _))
  have ls : 1-r+r=1 := sub_add_cancel ..
  have mid : (1-r)*γ + r*1 = plus := by
    unfold r
    field_simp
    ring
  have paid := Rows.costs_mix z hγ one_pos hl hr ls first
    (Rows.forgetIndex le_sup_left last)
  rw [mid] at paid
  exact paid

theorem compare_scaled {D A e δ : ℝ} {ρ : PL}
    (cert : BinaryDepth.Certificates V Y z b xProfile wave paidDepth γ plus)
    (hγ : 0 < γ) (hγp : γ < plus) (h1 : plus < 1)
    (hx : xProfile 0 ≤ yWall 0)
    (hY : ∀ W : View Plane E, V ≤ W → ∀ i, (paperDepth W ∅).Has
      ((paperDepth W ∅).ι (fun e => Y e i)) yWall)
    (hw : ∀ P : Plane, wave P ≤ max (P 0) 0) (hg : ∀ P, 0 ≤ paidDepth P)
    (hρ : ρ.Homog) (hp : ∀ P, 0 ≤ ρ P) (cap : ∀ P, ‖P‖ = 1 → ρ P ≤ 1)
    (hA : 0 < A) (shell : ∀ P, P 1 ≤ A * ρ P)
    (start : ArcCost.Allowance (fun P => max (xProfile P - yWall P) 0) C)
    (finish : ArcCost.Allowance ((ρ ⁻¹' Set.Icc 1 (2:ℝ)).indicator
       (fun P => max (P 1 - paidDepth P) 0)) D)
    (he : 0 < e) (hδ : 0 < δ) :
    ∀ᶠ u in G, J.center (V ⊔ View.copy !₂[0,1] b) u - J.center V u ≤
      n*C + (plus-γ)/(1-γ) * (J.center (V ⊔ View.copy axis z) u - J.center V u) +
      n*(D+e) + δ := by
  have paid := interpolate (J:=J) cert hγ hγp h1 hx hY hw start
  have hi (P : Plane) : ⟪!₂[0,1], P⟫ = P 1 := by simp [plane_inner]
  have bill : ArcCost.Allowance ((ρ ⁻¹' Set.Icc 1 (2:ℝ)).indicator
      (fun P => max (⟪!₂[0,1], P⟫ - paidDepth P) 0)) D := by
    simpa only [hi] using finish
  have ready := Rows.completion (ρ:=ρ)
    ((singleBand_finite Y xProfile).union (singleBand_finite z (plus • wave)))
    paid b !₂[0,1] paidDepth hg cert.pay hρ hp cap A hA
    (fun P => by rw [hi]; exact shell P) he bill hδ
  filter_upwards [ready] with u cost
  rw [Nat.card_fin] at cost
  linarith only [cost]

end UniformDigits.Whole.Endpoint
end
