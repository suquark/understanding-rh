-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Tables.PageSites

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead

def integerTarget (c : RawCode) : Bool :=
  live c.coeff && decide (∀ i, c.coeff i = (c.coeff i).num)

/-- The sum of absolute entries of an integral target. The integerTarget
check ensures that each numerator is the entry itself. -/
def l1Mass (c : RawCode) : ℕ := ∑ i, (c.coeff i).num.natAbs

structure Job where
  primes : Finset Nat.Primes
  cell : RawCode
  ok : integerTarget cell = true
  rate : ℚ
  rate_pos : 0 < rate

noncomputable section
open scoped Classical
variable {K : Subfield ℂ} (w : ℚ ≃+* K)

def placeOf (p : Nat.Primes) : FinPlace K :=
  ⟨p,fun x => ⟨w.symm x,by
    rw [← map_ratCast w, Rat.cast_id,w.apply_symm_apply]⟩⟩

variable [NumberField K]

lemma placeOf_res (v : FinPlace K) : placeOf w v.resPrime = v := FinPlace.ext_prime rfl

omit [NumberField K] in
lemma integer_use {c : RawCode} (h : integerTarget c = true) :
    c.tensor w ≠ 0 ∧ c.tensor w = fun i => ((c.coeff i).num:K) := by
  simp only [integerTarget,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨(live_iff w _).mp h.1,?_⟩
  funext i
  exact (congrArg w (h.2 i)).trans (map_intCast w _)

lemma project_job (s : Finset Nat.Primes) (c : RawCode) (h : integerTarget c = true) :
    actual (K:=K) (s.image (placeOf w),c.obj w,l1Mass c) := by
  obtain ⟨nz,eq⟩ := integer_use w h
  refine ⟨sites (support c),Fin c.n,inferInstance,c.layout.map Survey.site,
    fun i => (c.coeff i).num, sites_ok _,support_ok (Finset.Subset.refl _),?_,?_,?_⟩
  · rwa [← eq]
  · rw [print_eq,eq]
  simp only [l1Mass,Charges.mass,finsum_eq_sum_of_fintype]

def Job.task (j : Job) : Unified.Task K :=
  ⟨(j.primes.image (placeOf w),j.cell.obj w,l1Mass j.cell),project_job w _ _ j.ok,
    j.rate,j.rate_pos⟩

lemma Job.mem (j : Job) {p : Nat.Primes} :
    placeOf w p ∈ (j.task w).primes ↔ p ∈ j.primes := by
  change placeOf w p ∈ j.primes.image (placeOf w) ↔ _
  refine ⟨?_,fun h => Finset.mem_image_of_mem _ h⟩
  intro h
  obtain ⟨q,hq,e⟩ := Finset.mem_image.mp h
  have eq : q = p := congrArg FinPlace.prime e
  exact eq ▸ hq

theorem job_full (d : Unified.Task K) : ∃ j : Job, j.task w = d := by
  obtain ⟨⟨P,x,m⟩,⟨B,X,fin,L,z,rat,loc,nz,eq,mass⟩,r,hpos⟩ := d
  let T := fun x => (z x : K)
  obtain ⟨c,e,lay,te,_⟩ := RawCode.represents w (L.map index) T
  have teq : c.coeff = fun i => (z (e i) : ℚ) := by
    funext i
    apply w.injective
    rw [map_intCast]
    exact congrFun te i
  have h : integerTarget c = true := by
    simp only [integerTarget,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨(live_iff w _).mpr ?_,?_⟩
    · change c.tensor w ≠ 0
      rw [te]
      exact fun h => nz (funext fun i => by simpa [T] using congrFun h (e.symm i))
    · simp [teq]
  refine ⟨⟨P.image FinPlace.resPrime,c,h,r,hpos⟩,Unified.Task.ext ?_ rfl⟩
  have pt : (P.image FinPlace.resPrime).image (placeOf w) = P := by
    rw [Finset.image_image,show placeOf w ∘ FinPlace.resPrime = (id:FinPlace K → FinPlace K) from
      funext (placeOf_res w),Finset.image_id]
  have here : c.obj w = x := by
    refine (named lay te).trans ?_
    exact (congrArg (Obj.map index) eq.symm).trans (as_named x)
  have cost : l1Mass c = m := by
    change m = Charges.mass z at mass
    rw [mass,l1Mass,teq]
    simp only [Rat.num_intCast]
    exact (finsum_eq_sum_of_fintype _).symm.trans
      (finsum_comp_equiv e (f:=fun a => (z a).natAbs))
  exact Prod.ext pt (Prod.ext here cost)

end
end Certified.RationalRead
end
