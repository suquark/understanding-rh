module
public import RH.Certificates.Tables.PageReindex

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead

open scoped Classical
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

theorem PrimeRule.cover {v : FinPlace K} {B : Finset Plane}
    (rat : RationalSites B) {q : LocalTest (Obj K Plane)} (h : AtPrime B v q) :
    ∃ r : PrimeRule, r.check v.resPrime.val = true ∧
      r.showAt w v.resPrime.val = q.map (Obj.map snap) := by
  cases h with
  | one =>
    refine ⟨.one,rfl,?_⟩
    simp only [showAt,read,LocalTest.map,gridOne_eq,map_one]
  | bounds L T sub i nz top k exp =>
    obtain ⟨a⟩ := Copy.exists_rep w L T
    let j := a.e.symm i
    have eq : w (a.c.coeff j) = T i := (a.coord j).trans (congrArg T (a.e.apply_symm_apply i))
    have nz' : w (a.c.coeff j) ≠ 0 := eq.symm ▸ nz
    have bound := (maximum_iff w v a.c.coeff j).mpr ⟨nz',fun r => by
      rw [a.coord,eq]; exact top _⟩
    have price := (exp_eq w v ((map_ne_zero_iff w w.injective).mp nz')).symm
    rw [eq,exp] at price
    refine ⟨.bounds a.c j,bound,?_⟩
    simp only [showAt,read,LocalTest.map,a.page,price]
  | product L M T U nt nu =>
    obtain ⟨a⟩ := Copy.exists_rep w L T
    obtain ⟨b⟩ := Copy.exists_rep w M U
    refine ⟨ .product a.c b.c,by simp [check,a.nz nt,b.nz nu],?_⟩
    have eq : ticket (L.prod M) (tmul T U) = ticket L T * ticket M U := rfl
    simp only [showAt,read,LocalTest.map,gridProduct_eq,a.page,b.page,eq,map_mul]
  | scalar L T c nt nc k exp =>
    obtain ⟨a⟩ := Copy.exists_rep w L T
    let b := w.symm c
    have nz : b ≠ 0 := (map_ne_zero_iff w.symm w.symm.injective).mpr nc
    have price := (exp_eq w v nz).symm
    rw [show w b = c from w.apply_symm_apply c, exp] at price
    have next := a.next (z:=b • a.c.coeff) (V:=c • T) (fun i => by
      change w (b * a.c.coeff i) = c * T (a.e i)
      rw [map_mul,a.coord,show w b = c from w.apply_symm_apply _])
    refine ⟨.scalar a.c b,by simp [check,a.nz nt,nz],?_⟩
    simp only [showAt,read,LocalTest.map,a.page,next,price]
  | kernel L M T U nt nu f pure hi eq =>
    obtain ⟨a⟩ := Copy.exists_rep w L T
    obtain ⟨b⟩ := Copy.exists_rep w M U
    obtain ⟨u,ok⟩ := a.collate b v f pure hi eq
    refine ⟨.kernel a.c b.c u,by simp [check,a.nz nt,b.nz nu,ok],?_⟩
    simp only [showAt,read,LocalTest.map,a.page,b.page]
  | binary L T U s hs sub hl nt nu nz =>
    obtain ⟨a⟩ := Copy.exists_rep w L T
    let z := w.symm ∘ U ∘ a.e
    let b : Copy w L U := ⟨write a.c z,a.e,a.lay,funext fun _ => w.apply_symm_apply _⟩
    let d : Copy w L (T+U) := ⟨write a.c (a.c.coeff + z),a.e,a.lay,funext fun i => by
      change w (a.c.coeff i + w.symm (U (a.e i))) = T (a.e i) + U (a.e i)
      rw [map_add,w.apply_symm_apply]
      exact congrArg (· + U (a.e i)) (a.coord i)⟩
    obtain ⟨m,g,inj,eq⟩ := marks_full (s.image index)
    have rs : RationalSites s := fun x h => rat x (sub h)
    have tag : Obj.map snap (sharedBit K s) = sharedBit K s := by
      apply on_grid rs
      exact (Layout.supp_pi _).trans <| Set.iUnion_subset fun i =>
        (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property)
    refine ⟨.binary a.c z m g,?_,?_⟩
    · simp only [check,Bool.and_eq_true,decide_eq_true_eq,eq]
      exact ⟨⟨⟨a.nz nt,b.nz nu⟩,d.nz nz⟩,fun _ _ e => inj e,hs.image _,
        support_cover a.lay hl⟩
    have htag := gridBit_eq g w inj
    rw [eq,sites_exact rs] at htag
    simp only [showAt,read,LocalTest.map,htag,tag]
    exact congr (congr (congr (congrArg LocalTest.binary a.page) b.page) d.page) rfl

end Certified.RationalRead
end
