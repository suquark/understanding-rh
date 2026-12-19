module
public import RH.Coefficients.Sectors.Axes
public import RH.Coefficients.Grading.SectorFamilyPure
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (F : Family G v (id : Plane → Plane))
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

variable (hv : IsNonarchimedean v)
variable {Y J : Type} [Finite Y] [Finite J]

include hv in
theorem diagonal
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView ≤ a.degreeView.comap r)
    (hl : b.label.center ≤ a.label.center)
    (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    {η : ℝ}
    (hscore : ∀ e, u (r e) ≠ 0 →
      b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    F.graded b ≤ F.graded a + value G η := by
  apply Panel.toCosts.mpr
  apply Costs.of_le
  rintro ⟨⟨n,e⟩,hn,hb⟩
  let E := Equiv.prodCongr (Equiv.refl (Fin n → L)) (Word.congr r n e)
  let U (w : Word n (r e)) := ∏ i, u (w i)
  have hpure : (a.wordLayout n (r e)).view.Pure U := by
    rw [a.view_wordLayout]
    exact View.pure_prod (fun i _ =>
      hu.pull (f := fun w : Word n (r e) => w i) (fun _ _ _ h => h i))
  let A := fun x => a.sector n (r e) x * U x.2
  have eq : b.sector n e = A ∘ E := by
    funext x
    simp only [sector_apply, hcoeff, Finset.prod_mul_distrib]
    rfl

  have ha : a.sector n (r e) ≠ 0 := by
    intro gone
    apply hb
    rw [eq]
    ext
    simp [A,gone]
  refine ⟨⟨⟨n,r e⟩,hn,ha⟩,?_⟩
  have one : ∀ᶠ z in G, F.view (b.sectorView n e) (b.sector n e) z ≤
      F.view (a.sectorView n (r e)) A z := by
    rw [eq]
    apply F.view_ires hv
    have rev : View.push E (A ∘ E) = A := by simp [View.push_equiv,Function.comp_def]
    have aux : b.sectorView n e ≤ (a.sectorView n (r e)).comap E :=
      fun _ _ _ h => ⟨fun i => hl (h.1 i), fun i => hr (h.2 i)⟩
    have k := View.ires_of_push (disc hv) (A ∘ E) E aux
    rwa [rev] at k
  have two : ∀ᶠ z in G, F.view (a.sectorView n (r e)) A z ≤
      F.view (a.sectorView n (r e)) (a.sector n (r e)) z +
      ↑(a.score (r e) + n * η - b.score e) := by
    rw [a.sectorView_eq]
    refine F.add_column hv (a.label.center.pow n) (a.wordLayout n (r e))
      (a.sector n (r e)) U hpure ?_
    intro w hw
    have hne := Finset.prod_ne_zero_iff.mp hw
    have hs (i) (hi : i ∈ Finset.univ) :
        b.score (r.symm (w i)) + Real.log (v (u (w i))) ≤ a.score (w i) + η := by
      simpa using hscore (r.symm (w i)) (by simpa using hne i hi)
    unfold U
    rw [le_sub_iff_add_le', map_prod,
      Real.log_prod (fun i hi => v.eq_zero.not.mpr (hne i hi))]
    simpa only [Finset.sum_add_distrib, ← map_sum, w.sum_eq, r.symm_apply_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum hs

  filter_upwards [one,two] with z hi lo
  have cap := hi.trans lo
  rw [F.view_live _ _ (sector_live b hb), F.view_live _ _ (sector_live a ha),
    ←WithBot.coe_add,WithBot.coe_le_coe] at cap
  unfold seen at cap
  simp only [grade]
  rw [div_le_iff₀ (by exact_mod_cast hn),add_mul,div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
  linarith only [cap]

include hv in
lemma diagonal_rev 
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hn : ∀ d, u d ≠ 0)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center = a.label.center)
    (hc : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    (hs : ∀ e, a.score (r e) ≤ b.score e + Real.log (v (u (r e)))) :
    F.graded a ≤ F.graded b := by
  rw [← add_zero (F.graded b), ← Panel.value_zero]
  refine F.diagonal hv b a r.symm (fun e => (u (r e))⁻¹) ?_ ?_ hl.ge ?_ ?_
  · rw [hr]; exact (hu.comap r).hom invMonoidHom
  · exact le_of_eq (by ext; simp only [hr, View.rel_comap, AddEquiv.apply_symm_apply])
  · intro l d; simp [hc, hn]
  · intro d _; simpa using (hs (r.symm d))

/- If the factors in a diagonal map are invertible and the scores
exact, we have equality of pressures. -/
include hv in
lemma diagonal_eq 
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hn : ∀ d, u d ≠ 0)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center = a.label.center)
    (hc : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    (hs : ∀ e, b.score e + Real.log (v (u (r e))) = a.score (r e)) :
    F.graded b = F.graded a := by
  apply le_antisymm
  · simpa using F.diagonal hv a b r u hu hr.le hl.le hc (η := 0) (by simp [hs])
  exact F.diagonal_rev hv a b r u hn hu hr hl hc (fun e => (hs e).ge)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
