module
public import RH.Certificates.Detection.RationalProgram
public import RH.Digits.Recovery.Signals.LabelOps
public import RH.Prices.Places.Columns.OffsetColumns

/-! Each tag selects one actual row from a larger product of local alphabets.
Its letter at the origin determines the whole input label. A map of
labels defines a restriction by matching one pair of local letters per
site, even when several columns occupy the same site. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

structure Array (X : Type) where
  c : RawCode
  tag : X → Fin c.n

variable {X Y : Type}
namespace Array

variable (a : Array X) (b : Array Y) (f : Y → X)

abbrev like (s : Grid) : X → X → Prop := fun x y => a.c.sameAt s (a.tag x) (a.tag y)

structure Exact : Prop where
  origin : ∀ {x y}, a.like 0 x y → x = y
  active : ∀ x, a.c.coeff (a.tag x) = 1
  support : ∀ i, a.c.coeff i ≠ 0 → ∃ x, a.tag x = i

def Copies : Prop :=
  ∀ s : Grid, s ≠ 0 → ∀ y y', a.like s (f y) (f y') → b.like s y y'

def site : Fin (b.c.m+1) → Grid := Fin.cons 0 b.c.site

variable (ys : Labels Y)

def factor (s : Grid) (i : Fin a.c.n × Fin b.c.n) : ℚ :=
  if ∃ y ∈ ys.all, a.c.sameAt s (a.tag (f y)) i.1 ∧ b.c.sameAt s (b.tag y) i.2
  then 1 else 0

def wire : RawRestrict.Witness a.c b.c :=
  ⟨b.c.m+1, b.site, fun k => a.factor b f ys (b.site k), 1⟩

lemma exact_at (s : Grid) (i j : Fin a.c.n × Fin b.c.n)
    (h : a.c.sameAt s i.1 j.1) (k : b.c.sameAt s i.2 j.2) :
    a.factor b f ys s i = a.factor b f ys s j := by
  have same (c : RawCode) {r t : Fin c.n} (e : c.sameAt s r t) (u : Fin c.n) :
      c.sameAt s u r ↔ c.sameAt s u t :=
    ⟨fun g q hq => (g q hq).trans (e q hq), fun g q hq => (g q hq).trans (e q hq).symm⟩
  simp only [factor,same _ h,same _ k]

lemma local_ok : (a.wire b f ys).localOK (rel a.c) (rel b.c) = true := by
  rw [Kernel.localOK,decide_eq_true_eq]
  intro n i j h k
  exact a.exact_at b f ys (b.site n) i j (of_decide_eq_true h) (of_decide_eq_true k)

lemma full (y : Y) : (a.wire b f ys).entry (a.tag (f y), b.tag y) = 1 := by
  rw [Kernel.entry]
  change 1 * _ = (1:ℚ)
  rw [one_mul]
  apply Finset.prod_eq_one
  intro k _
  exact ite_eq_left ⟨y,ys.cover y,fun _ _ => rfl,fun _ _ => rfl⟩

lemma recover (ha : a.Exact) (p : a.Copies b f) (x : X) (j : Fin b.c.n)
    (hj : (a.wire b f ys).entry (a.tag x,j) ≠ 0) :
    ∃ y, f y = x ∧ b.tag y = j := by
  have hit (k : Fin (b.c.m+1)) :
      ∃ y, a.like (b.site k) (f y) x ∧ b.c.sameAt (b.site k) (b.tag y) j := by
    have ne : a.factor b f ys (b.site k) (a.tag x,j) ≠ 0 := by
      intro z
      apply hj
      rw [Kernel.entry]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) z)
    by_contra fail
    apply ne
    exact ite_eq_right (fun ⟨y,_,e⟩ => fail ⟨y,e⟩)
  obtain ⟨y,h,s⟩ := hit 0
  rw [site,Fin.cons_zero] at h s
  have e := ha.origin h
  refine ⟨y,e,b.c.ok.1 _ _ ?_⟩
  intro k
  by_cases hz : b.c.site k = 0
  · exact s k hz
  obtain ⟨z,l,w⟩ := hit k.succ
  rw [site,Fin.cons_succ,← e] at l
  rw [site,Fin.cons_succ] at w
  exact (p _ hz z y l k rfl).symm.trans (w k rfl)

lemma sum_at (ha : a.Exact) (hb : b.Exact) (p : a.Copies b f) (j : Fin b.c.n) :
    b.c.coeff j = ∑ i, a.c.coeff i * (a.wire b f ys).entry (i,j) := by
  have unique {i} (hi : a.c.coeff i * (a.wire b f ys).entry (i,j) ≠ 0) :
      ∃ y, b.tag y = j ∧ a.tag (f y) = i := by
    obtain ⟨x,rfl⟩ := ha.support i (left_ne_zero_of_mul hi)
    obtain ⟨y,eq,h⟩ := a.recover b f ys ha p x j (right_ne_zero_of_mul hi)
    exact ⟨y,h,congrArg a.tag eq⟩
  by_cases nz : b.c.coeff j ≠ 0
  · obtain ⟨y,rfl⟩ := hb.support _ nz
    rw [Finset.sum_eq_single_of_mem (a.tag (f y)) (Finset.mem_univ _),ha.active,hb.active,
      a.full b f ys y,one_mul]
    intro i _ ne
    by_contra bad
    obtain ⟨z,t,q⟩ := unique bad
    have e : z = y := hb.origin (fun k _ => congrArg (b.c.color k) t)
    exact ne (q.symm.trans (congrArg (a.tag ∘ f) e))
  · rw [not_not.mp nz]
    symm
    apply Finset.sum_eq_zero
    intro i _
    by_contra bad
    obtain ⟨y,rfl,_⟩ := unique bad
    exact nz (by rw [hb.active]; exact one_ne_zero)

theorem accepted (ha : a.Exact) (hb : b.Exact) (p : a.Copies b f) :
    RawRestrict.accept a.c b.c (a.wire b f ys) = true := by
  simp only [RawRestrict.accept,Kernel.check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨a.local_ok b f ys,a.sum_at b f ys ha hb p⟩

open RationalOnly
open scoped Certified.RationalRead.Sparse

def request : Request := Request.res a.c b.c (Encodable.encode (a.wire b f ys))

theorem emitted (ha : a.Exact) (hb : b.Exact) (p : a.Copies b f) :
    (a.request b f ys).emit = some (.le (.var b.c) (.var a.c)) := by
  rw [request,Request.res,Request.emit,RawRestrict.encode_wins,
    ite_eq_left (a.accepted b f ys ha hb p)]

end Array

end ExactPrice.Pullback
end
