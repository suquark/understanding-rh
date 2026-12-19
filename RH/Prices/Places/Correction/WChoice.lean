module
public import RH.Prices.Places.Correction.WRepair
public import Mathlib.Order.Filter.Map
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Keep the two branches of each maximum until the input is known. The
    tolerance is shared across all branches and never depends on that input. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open scoped Classical
open Filter
variable {X Ω : Type*}

abbrev Choice (X : Type*) := Finset (Finset (Line X))

def Accept (r : Choice X) (x : X → ℝ) (δ : ℝ) := ∃ s ∈ r, Fits s x δ

def both (r t : Choice X) : Choice X := (r ×ˢ t).image (fun z => z.1 ∪ z.2)

lemma and_iff (r t : Choice X) (x : X → ℝ) (δ : ℝ) :
    Accept (both r t) x δ ↔ Accept r x δ ∧ Accept t x δ := by
  constructor
  · rintro ⟨w,hw,a⟩
    obtain ⟨⟨s,h⟩,m,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨u,v⟩ := Finset.mem_product.mp m
    exact ⟨⟨s,u,fun f hf => a f (Finset.mem_union_left _ hf)⟩,
      ⟨h,v,fun f hf => a f (Finset.mem_union_right _ hf)⟩⟩
  rintro ⟨⟨s,hs,a⟩,⟨w,hw,b⟩⟩
  exact ⟨s ∪ w,Finset.mem_image.mpr ⟨(s,w),Finset.mem_product.mpr ⟨hs,hw⟩,rfl⟩,
    fun f hf => (Finset.mem_union.mp hf).elim (a f) (b f)⟩

lemma union_iff (r t : Choice X) (x : X → ℝ) (δ : ℝ) :
    Accept (r ∪ t) x δ ↔ Accept r x δ ∨ Accept t x δ := by
  simp only [Accept,Finset.mem_union,or_and_right,exists_or]

lemma accepts (r : Choice X) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, Accept r x d → ∃ y, Accept r y 0 ∧ ∀ i, |y i-x i| ≤ e := by
  induction r using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,fun _ h => by simp [Accept] at h⟩
  | @insert s r _ ih =>
    obtain ⟨a,ha,f⟩ := tolerance s he
    obtain ⟨b,hb,g⟩ := ih
    refine ⟨_,lt_min ha hb,?_⟩
    rintro x ⟨w,m,p⟩
    rcases Finset.mem_insert.mp m with rfl|m
    · obtain ⟨y,q,h⟩ := f x (fun i hi => (p i hi).trans (min_le_left ..))
      exact ⟨y,⟨_,Finset.mem_insert_self ..,q⟩,h⟩
    obtain ⟨y,⟨t,ht,q⟩,h⟩ := g x ⟨w,m,fun i hi => (p i hi).trans (min_le_right ..)⟩
    exact ⟨y,⟨_,Finset.mem_insert_of_mem ht,q⟩,h⟩

variable {G : Filter Ω} {A : Ω → X → ℝ}

def Valid (G : Filter Ω) (A : Ω → X → ℝ) (r : Choice X) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, Accept r (A u) δ

abbrev Request (G : Filter Ω) (A : Ω → X → ℝ) := Finset {r : Choice X // Valid G A r}

lemma list (q : Request G A) : ∃ r, Valid G A r ∧
    ∀ x δ, Accept r x δ ↔ ∀ a ∈ q, Accept a.val x δ := by
  induction q using Finset.induction_on with
  | empty =>
    exact ⟨{∅},fun _ _ => Eventually.of_forall fun _ => by simp [Accept,Fits],
      by simp [Accept,Fits]⟩
  | @insert a q _ ih =>
    obtain ⟨r,h,e⟩ := ih
    refine ⟨both a.val r,fun δ hd => ?_,fun x δ => ?_⟩
    · filter_upwards [a.property _ hd,h _ hd] with _ l k
      exact (and_iff ..).mpr ⟨l,k⟩
    rw [and_iff,Finset.forall_mem_insert,e]

lemma responds (q : Request G A) {e : ℝ} (he : 0 < e) :
    ∀ᶠ u in G, ∃ y, (∀ a ∈ q, Accept a.val y 0) ∧ ∀ i, |y i-A u i| ≤ e := by
  obtain ⟨r,h,k⟩ := list q
  obtain ⟨d,hd,g⟩ := accepts r he
  filter_upwards [h d hd] with u hu
  obtain ⟨y,f,near⟩ := g _ hu
  exact ⟨y,(k y 0).mp f,near⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
