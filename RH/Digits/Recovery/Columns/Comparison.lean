module
public import RH.Digits.Recovery.Columns.Leading
public import RH.Bounds.Lower.DemandIce
import RH.Prices.Rules.Basic

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open MvPolynomial Graded
open scoped Classical
namespace UniformDigits.BinomialRead.Columns

variable {L I : Type} [Fintype I]
    (V : View Plane L) (row : I → Pair) (p : I → Plane) (a : I → ℝ)
    (z : I → L → ZMod 2) (S : I → Prop)

/-- Copy the common bit of S at its power site. The result keeps an
independent diagonal for each row in S and all other rows unchanged.
No finite field larger than the binary field occurs. -/
theorem compare [Finite L] {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod 2))
    {t : ℝ} (ht : 0 < t) (v : Plane) (d₀ : L → ZMod 2)
    (c w : I → ℝ) (y : I → L → ZMod 2) {E : ℝ}
    (hs : ∀ i, S i → p i = v)
    (hz : ∀ i, S i → z i = d₀) (hin : ∀ i, S i → y i = 0)
    (hout : ∀ i, ¬S i → y i = z i)
    (hc : ∀ i, ¬ S i → c i = a i) (hw : ∀ i, ¬S i → w i = 0)
    (h : Compatible S a w c E) :
    J.toFamily.graded ((table (V ⊔ View.copy v d₀) row p c y).graded t) ≤
      J.toFamily.graded ((table V row p a z).graded t) + value G (bill S E/t) := by
  let W := V ⊔ View.copy v d₀
  choose P hp hf using h.polynomial
  have he (e : Deg I I) (j : ZMod 2) :
      Pay S a (Finsupp.weight c (e.2.filter S) + bill S E) (P (e.2.filter S) j) := by
    simpa only [project] using hp (e.2.filter S) j
  refine J.toFamily.graded_transform (trivAV_ultra _) (R:=(ZMod 2)) (Q:=(ZMod 2))
    ⟨RingHom.id (ZMod 2), trivAV_le_one, id, V.center, fun _ _ _ h => h,
      v,d₀, ?_, (fun _ d e j => kernel S (P (e.2.filter S) j) d e),
      kernel_pure V row p a z S W c y t v hs P,?_,?_,?_⟩
  · intro _ _ _ k
    exact ⟨⟨k.1.1,k.2⟩,k.1.2⟩
  · intro l e j
    exact ((P (e.2.filter S) j).support.image (put S e)).finite_toSet.subset
      (limited V row p a z S t l e _)
  · refine ⟨cutWeight S w,fun l e j => ?_⟩
    rw [finsum_eq_single _ (⟨l,rfl⟩ : {l' // id l' = l})
      (fun x hx => (hx (Subtype.ext x.property)).elim)]
    rw [Subsingleton.elim (Classical.propDecidable (d₀ l = j)) (ZMod.decidableEq 2 (d₀ l) j)]
    apply leading V row p a z S W c y hin hout w hw l e t (P (e.2.filter S) j) (d₀ l) j
    · exact fun m hm => (he e j m (mem_support_iff.mp hm)).1
    have hx := hf (e.2.filter S) j (valueAt z l) (d₀ l)
      (fun i hi => by rw [valueAt,hz i hi])
    have hprod : (∏ i ∈ Finset.univ.filter S, (X i : Poly I) ^ (e.2.filter S) i) =
        ∏ i ∈ Finset.univ.filter S, (X i : Poly I) ^ e.2 i :=
      Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [project,hprod] at hx
    exact hx
  · intro _ d e j hx
    exact price V row p a z S t ht W c y hc d e _ _ (he e j) (right_ne_zero_of_mul hx)

end UniformDigits.BinomialRead.Columns
end
