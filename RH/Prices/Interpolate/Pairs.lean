module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Interpolate.PairedDraft

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open ShortFit Filter
open scoped Classical Pointwise
namespace InsertRows
variable {K S T : Type} [Field K]

theorem smaller {F : Filter (Obj K S → ℝ)} (law : Sheet F id) {G : Filter (Obj K S → ℝ)} (sub : G ≤ F) :
    Sheet G id where
  zero := law.zero.filter_mono sub
  nonneg x := (law.nonneg x).filter_mono sub
  mul a b := (law.mul a b).filter_mono sub
  tx h c := (law.tx h c).filter_mono sub

private theorem prodValue {I Ω : Type*} {p : Ω → Obj K S → ℝ}
    {G : Filter Ω} (law : Sheet G p)
    (s : Finset I) (a : I → Obj K S) (nz : ∀ x ∈ s, a x ≠ 0) :
    ∀ᶠ w in G, p w (∏ x ∈ s, a x) = ∑ x ∈ s, p w (a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using law.one
  | insert x s hx ih =>
    have k (y) (m : y ∈ s) := nz y (Finset.mem_insert_of_mem m)
    filter_upwards [ih k,law.mul (nz x (Finset.mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr k)] with p h e
    rw [Finset.prod_insert hx,Finset.sum_insert hx,← h]
    exact e

lemma draft_zero (r : Book K T) : ∀ᶠ q in r.draft, q 0 = 0 :=
  r.stages.mpr (Eventually.of_forall fun _ _ _ _ => by simp [ShortFit.read])

/-- Only the upper half of the product rule is needed before correction. -/
private lemma draft_prod (r : Book K T) {I : Type*} (s : Finset I)
    (a : I → Obj K T) (nz : ∀ x ∈ s, a x ≠ 0) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ q in r.draft, q (∏ x ∈ s, a x) ≤ (∑ x ∈ s, q (a x))+d := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    filter_upwards [r.multiplicative one_ne_zero one_ne_zero hd] with q h
    simp only [one_mul,abs_le] at h
    rw [Finset.prod_empty,Finset.sum_empty,zero_add]
    linarith only [h.1]
  | insert x s hx ih =>
    have k (y) (m : y ∈ s) := nz y (Finset.mem_insert_of_mem m)
    filter_upwards [ih k (half_pos hd),r.multiplicative (nz x (Finset.mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr k) (half_pos hd)] with q h e
    rw [Finset.prod_insert hx,Finset.sum_insert hx]
    linarith only [h,(abs_le.mp e).2]

variable [Finite T] {F : Filter (Obj K S → ℝ)}
  (i : S → T) (f : Bool → T → S) (t : Bool → ℝ)
  (left : ∀ j, Function.LeftInverse (f j) i)
  (nn : ∀ j, 0 ≤ t j) (unit : ∑ j, t j = 1)
include left nn unit

/-- A lower bound on one protected product controls all its factors
on the same pair of rows. -/
theorem protect (law : Sheet F id) (U : Obj K S → ℚ) (nu : ∀ x, 0 ≤ U x)
    (up : ∀ x, ∀ᶠ p in F, p x + 1 ≤ (U x:ℝ))
    (s : Finset (Obj K S)) :
    ∃ L : Filter ((Obj K S → ℝ) × (Obj K T → ℝ)), L.map Prod.fst = F ∧
      Tendsto Prod.snd L (FixedPower.wide f U).draft ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ w in L, ∀ x ∈ s, |w.2 (Obj.map i x) - w.1 x| ≤ ε) ∧
      (∀ y, ∀ ε : ℝ, 0 < ε → ∀ᶠ w in L, w.2 y ≤ boundReal f t w.1 y + ε) := by
  let A := s.erase 0
  have nz : ∀ x ∈ A, x ≠ 0 := fun _ m => (Finset.mem_erase.mp m).1
  let z := ∏ x ∈ A, x
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
  obtain ⟨L,eq,new,lo,hi⟩ := FixedPower.lift_one i f t left nn unit law U nu up hz
  have old : Tendsto Prod.fst L F := eq.le
  refine ⟨L,eq,new,?_,hi⟩
  intro ε he
  let δ := ε / ((A.card:ℝ) + 2)
  have pd : 0 < δ := by unfold δ; positivity
  have small : (A.card:ℝ) * δ + 2*δ = ε := by
    rw [← add_mul]
    exact mul_div_cancel₀ _ (by positivity)
  have de : δ ≤ ε := by linarith only [small,pd,mul_nonneg (Nat.cast_nonneg A.card) pd.le]
  have high (x) : ∀ᶠ w in L, w.2 (Obj.map i x) ≤ w.1 x + δ := by
    filter_upwards [hi (Obj.map i x) _ pd] with w q
    have h : ∑ j, t j = 1 := unit
    unfold boundReal at q
    simp_rw [Obj.leftInverse_map (left _) x] at q
    rwa [← Finset.sum_mul,h,one_mul] at q
  have power : ∀ᶠ w in L, w.2 (Obj.map i z) ≤ (∑ x ∈ A, w.2 (Obj.map i x)) + δ := by
    unfold z
    rw [map_prod]
    exact new.eventually (draft_prod _ A (Obj.map i) (by simpa using nz) pd)
  filter_upwards [old.eventually (prodValue law A id nz),power,lo _ pd,
    (eventually_all_finset A).mpr (fun x _ => high x),old.eventually law.zero,new.eventually (draft_zero _)]
      with w a b c h z1 z2
  change w.1 z = ∑ x ∈ A, w.1 x at a
  intro x hx
  by_cases e : x = 0
  · subst x
    change w.1 0 = 0 at z1
    simpa [z1,z2] using he.le
  have m := Finset.mem_erase.mpr ⟨e,hx⟩
  have d := Finset.single_le_sum (f:=fun y => w.1 y + δ - w.2 (Obj.map i y))
    (fun y hy => sub_nonneg.mpr (h y hy)) m
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← a] at d
  rw [abs_le]
  constructor
  · linarith only [d,b,c,small,pd]
  linarith only [h x m,de]

/-- Outside the protected list all price rules still hold on request.
Let the list range over the finite sets of old tensors. -/
theorem pairs (law : Sheet F id) (cap : ∀ x, ∃ b : ℝ, ∀ᶠ p in F, p x ≤ b) :
    ∃ L : Filter ((Obj K S → ℝ) × (Obj K T → ℝ)), ∃ r : Book K T,
      L.map Prod.fst = F ∧ Tendsto Prod.snd L r.draft ∧
      (∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in L, |z.2 (Obj.map i x) - z.1 x| ≤ ε) ∧
      (∀ y, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in L, z.2 y ≤ boundReal f t z.1 y + ε) := by
  choose c hc using cap
  let U (x : Obj K S) : ℚ := ⌈c x⌉₊ + 1
  have nu : ∀ x, 0 ≤ U x := fun _ => by unfold U; positivity
  have up (x) : ∀ᶠ p in F, p x + 1 ≤ (U x:ℝ) := by
    filter_upwards [hc x] with p h
    rw [show (U x:ℝ) = (⌈c x⌉₊:ℝ)+1 by simp [U]]
    exact add_le_add_left (h.trans (Nat.le_ceil _)) _
  choose H old new matchOld hi using protect i f t left nn unit law U nu up
  let L := Filter.bind atTop H
  have all (P : (Obj K S → ℝ) × (Obj K T → ℝ) → Prop)
      (h : ∀ s, ∀ᶠ w in H s, P w) : ∀ᶠ w in L, P w :=
    eventually_bind.mpr (Eventually.of_forall h)
  refine ⟨L,FixedPower.wide f U,?_,?_,?_,fun y ε he => all _ fun s => hi s y _ he⟩
  · apply le_antisymm
    · intro u hu
      exact all _ fun s => (show Tendsto Prod.fst (H s) F from (old s).le).eventually
        (show ∀ᶠ p in F, p ∈ u from hu)
    intro u hu
    obtain ⟨s,h⟩ := (eventually_bind.mp (show ∀ᶠ w in L, w.1 ∈ u from hu)).exists
    rw [← old s]
    exact h
  · intro u hu
    exact all _ fun s => (new s).eventually (show ∀ᶠ q in (FixedPower.wide f U).draft, q ∈ u from hu)
  intro x ε he
  apply eventually_bind.mpr
  filter_upwards [eventually_ge_atTop ({x} : Finset (Obj K S))] with s inc
  exact (matchOld s _ he).mono fun _ a => a x (inc (Finset.mem_singleton_self _))

end InsertRows
end
