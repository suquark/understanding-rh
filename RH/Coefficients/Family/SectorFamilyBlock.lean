module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Grading.SectorFamilyPiece
import all RH.Coefficients.Sectors.Comparison
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {L X I : Type} [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

open Graded.Transform Envelope
variable (hv : IsNonarchimedean v)
variable {L' Y J : Type} [Finite Y] [Finite J] [Finite L']
  {a : Graded K L X I} {b : Graded K L' Y J}
  {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)

include hv in
theorem cost_block {S : Finset Plane} (hs : S.Nonempty)
    {m n : ℕ} {e : Deg Y J} (live : b.sector n e ≠ 0)
    (sup : (T.dstView m n e).supp ⊆ S)
    (t : Finset (Deg X I)) (ht : t.Nonempty)
    (eq : T.output m n e = ∑ d ∈ t, T.piece m n e d) :
    ∀ᶠ u in G, ∃ d ∈ t, a.sector (m*n) d ≠ 0 ∧
      (m:ℝ) * (r.seen (b.sectorView n e) (b.sector n e) u + b.score e) ≤
        r.seen (a.sectorView (m*n) d) (a.sector (m*n) d) u + a.score d +
          (m*n:ℕ) * η + Ground.tax r.width S t.card := by
  let D := T.dstView m n e
  let U := fun d : ↥t => D.expand (T.piece m n e d)
  let cost (u : Ω) (d : ↥t) := read (r.val u) D.layout (U d)
  let C := fun u => Finset.univ.sup (cost u)
  have comb := r.laws.combine hs D.layout (by rw [View.supp_layout]; exact sup) C U
    (fun d => Eventually.of_forall fun u => Finset.le_sup (f:=cost u) (Finset.mem_univ d))
  have eq' : ∑ d, U d = D.expand (T.output m n e) := by
    rw [eq,View.expand_sum]
    exact Finset.sum_coe_sort t (fun d => D.expand (T.piece m n e d))
  have : Nonempty (↥t) := ht.to_subtype
  filter_upwards [r.output_pow hv T m n e live,comb,
    eventually_all.mpr (fun d : ↥t => r.source_limit hv T m n e d)] with u bound sum all
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (cost u)
  rw [eq',Fintype.card_coe] at sum
  have h := bound.trans sum
  rw [show C u = cost u i from hi] at h
  have live' : T.piece m n e i ≠ 0 := by
    intro gone
    simp [cost,U,gone,-WithBot.coe_mul] at h
  have le := h.trans (add_le_add_left (all i) _)
  have src : a.sector (m*n) i.val ≠ 0 := by
    intro gone
    simp [view,gone,-WithBot.coe_mul] at le
  refine ⟨i.val,i.prop,src,?_⟩
  rw [r.view_live _ _ (sector_live a src),←WithBot.coe_add,WithBot.coe_le_coe] at le
  linarith only [le,T.score (T.live live')]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
