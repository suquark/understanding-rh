module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Sandwich
import RH.Geometry.Integration.HingeComparison

/-! # Positive linear pricing on profiles which vanish near zero

The comparison of finite lists gives order for each positive temperature.
Every subsequent price uses the same hypotheses, without a model or a field.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {f g : PL} {a b t : ℝ}

lemma Flat.add (hf : Flat f) (hg : Flat g) : Flat (f + g) :=
  (Filter.Eventually.and hf hg).mono fun p ⟨u,v⟩ => by simp [u,v]

lemma Flat.neg (hf : Flat f) : Flat (-f) :=
  Filter.Eventually.mono hf fun _ h => by simp [h]

lemma Flat.sub (hf : Flat f) (hg : Flat g) : Flat (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma Flat.zero : Flat 0 := Filter.Eventually.of_forall fun _ => rfl

lemma Flat.sum {ι : Type} (s : Finset ι) {a : ι → PL} (h : ∀ i, Flat (a i)) :
    Flat (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Flat.zero
  | insert i s hi ih => simpa [hi] using (h i).add ih

lemma offers.add (ha : a ∈ offers t f) (hb : b ∈ offers t g) :
    a + b ∈ offers t (f + g) := by
  obtain ⟨l,m,hl,hm,h,rfl⟩ := ha
  obtain ⟨i,j,hi,hj,k,rfl⟩ := hb
  refine ⟨l ++ i,m ++ j,fun d hd => (List.mem_append.mp hd).elim (hl d) (hi d),
    fun d hd => (List.mem_append.mp hd).elim (hm d) (hj d),?_,?_⟩
  · rw [hinges_append,hinges_append,add_add_add_comm]
    exact add_le_add h k
  · simp only [quoteList_append]
    ring

lemma offers.weaken (ha : a ∈ offers t f) (hle : g ≤ f) : a ∈ offers t g := by
  obtain ⟨l,m,hl,hm,h,rfl⟩ := ha
  exact ⟨l,m,hl,hm,(add_le_add_left hle _).trans h,rfl⟩

lemma Flat.smul (hf : Flat f) (c : ℝ) : Flat (c • f) :=
  Filter.Eventually.mono hf fun _ h => by simp [h]

lemma Flat.excess (h : f 0 < g 0) : Flat ((f-g)⁺) :=
  ((f-g).continuous.continuousAt.eventually (gt_mem_nhds (sub_neg.mpr h))).mono
    fun _ hp => posPart_eq_zero.mpr hp.le

lemma pay_list (t : ℝ) {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    BoseMeasure.Pays t (hinges l) (quoteList t l) := by
  induction l with
  | nil => rw [hinges_nil, quoteList_nil]; exact .zero
  | cons p l ih =>
    rw [List.forall_mem_cons] at hl
    rw [hinges_cons, quoteList_cons, add_comm (quoteList t l)]
    exact (BoseMeasure.Pays.hinge hl.1).add (ih hl.2)

lemma offers.smul (ha : a ∈ offers t f) {c : ℝ} (hc : 0 ≤ c) :
    c * a ∈ offers t (c • f) := by
  obtain ⟨l,m,hl,hm,h,rfl⟩ := ha
  obtain ⟨s,hs,h₁,h₂⟩ := ((pay_list t hl).smul hc).toList
  obtain ⟨u,hu,h₃,h₄⟩ := ((pay_list t hm).smul hc).toList
  refine ⟨s,u,hs,hu,?_,by rw [mul_sub,h₂,h₄]⟩
  rw [← h₁,← h₃,← smul_add]
  intro p
  rw [PL.smul_apply,PL.smul_apply]
  exact mul_le_mul_of_nonneg_left (h p) hc

def Paid (t : ℝ) (f : PL) (r : ℝ) : Prop :=
  ∃ u ∈ offers t f, u ≤ r

lemma Paid.diff {h : PL} {c : ℝ} (lo : BoseMeasure.Pays t g a)
    (hi : BoseMeasure.Pays t h b) (dom : f + g ≤ h) (cost : b - a ≤ c) :
    Paid t f c := by
  obtain ⟨u,hu,e,r⟩ := lo.toList
  obtain ⟨v,hv,j,s⟩ := hi.toList
  exact ⟨b-a,⟨u,v,hu,hv,by rw [← e,← j]; exact dom,by rw [r,s]⟩,cost⟩

/-- A nonnegative ceiling applies even before a setup is supplied.
At positive temperature, Flat.le_offer works for arbitrary signed offers. -/
lemma Paid.bound {r : ℝ} (h : Paid t f r) (hr : 0 ≤ r) : quote t f ≤ r := by
  obtain ⟨u,hu,hl⟩ := h
  by_cases hb : BddBelow (offers t f)
  · exact (csInf_le hb hu).trans hl
  · rwa [quote,Real.sInf_of_not_bddBelow hb]

namespace Flat

lemma upper (hf : Flat f) (ht : 0 < t) : (offers t f).Nonempty := by
  obtain ⟨u,hu,_⟩ := finite_hinge_bounds hf ht 1 one_pos
  exact ⟨u,hu⟩

lemma le_offer (hf : Flat f) (ht : 0 < t) (ha : a ∈ offers t f) : quote t f ≤ a := by
  obtain ⟨b,hb⟩ := hf.neg.upper ht
  apply csInf_le _ ha
  refine ⟨-b,fun u hu => ?_⟩
  have h := offers.add hu hb
  rw [add_neg_cancel] at h
  obtain ⟨l,m,hl,hm,h,he⟩ := h
  rw [zero_add] at h
  linarith only [he,ArcCost.Allowance.monotone ht hl hm h]

lemma quote_mono (hf : Flat f) (hg : Flat g) (ht : 0 < t) (h : f ≤ g) :
    quote t f ≤ quote t g :=
  le_csInf (hg.upper ht) fun _ hu => hf.le_offer ht (offers.weaken hu h)

lemma quote_paid (hf : Flat f) (hg : Flat g) (ht : 0 < t) {c : ℝ} (h : Paid t (f-g) c) :
    quote t f - quote t g ≤ c := by
  obtain ⟨u,hu,hu'⟩ := h
  rw [sub_le_comm]
  refine le_csInf (hg.upper ht) fun v hv => ?_
  have h' := offers.add hu hv
  rw [sub_add_cancel] at h'
  linarith only [hu',hf.le_offer ht h']

lemma quote_add_le (hf : Flat f) (hg : Flat g) (ht : 0 < t) :
    quote t (f + g) ≤ quote t f + quote t g := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (hf.upper ht) fun u hu => (hf.add hg).quote_paid hg ht ?_
  rw [add_sub_cancel_right]
  exact ⟨u,hu,le_rfl⟩

lemma quote_add (hf : Flat f) (hg : Flat g) (ht : 0 < t) :
    quote t (f + g) = quote t f + quote t g := by
  apply le_antisymm (hf.quote_add_le hg ht)
  have h := hf.neg.quote_add_le (hf.add hg) ht
  rw [neg_add_cancel_left] at h
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨a,ha,b,hb,c⟩ := finite_hinge_bounds hf ht ε he
  linarith only [h,c,hf.le_offer ht ha,hf.neg.le_offer ht hb]

lemma quote_zero (ht : 0 < t) : quote t 0 = 0 := by
  have h := Flat.zero.quote_add Flat.zero ht
  rw [add_zero] at h
  linarith

lemma quote_neg (hf : Flat f) (ht : 0 < t) : quote t (-f) = -quote t f := by
  have h := hf.quote_add hf.neg ht
  rw [add_neg_cancel,quote_zero ht] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma quote_smul (hf : Flat f) (ht : 0 < t) (ha : 0 < a) :
    quote t (a • f) = a * quote t f := by
  have aux {g : PL} (hg : Flat g) {c : ℝ} (hc : 0 < c) :
      quote t (c • g) ≤ c * quote t g := by
    apply (div_le_iff₀' hc).mp
    refine le_csInf (hg.upper ht) fun u hu => (div_le_iff₀' hc).mpr ?_
    exact (hg.smul c).le_offer ht (offers.smul hu hc.le)
  apply le_antisymm (aux hf ha)
  have l := aux (hf.smul a) (inv_pos.mpr ha)
  rw [inv_smul_smul₀ ha.ne',inv_mul_eq_div,le_div_iff₀' ha] at l
  exact l

lemma quote_sum {ι : Type} (s : Finset ι) (f : ι → PL) (h : ∀ i, Flat (f i))
    (hg : Flat g) (ht : 0 < t) :
    quote t ((∑ i ∈ s, f i) + g) = (∑ i ∈ s, quote t (f i)) + quote t g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_assoc,add_assoc,
      (h i).quote_add ((Flat.sum s h).add hg) ht,ih]

end Flat

end OAI.NumberTheory.ExtendedRiemannHypothesis
