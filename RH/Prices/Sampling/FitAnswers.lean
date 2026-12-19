module
public import RH.Prices.Sampling.FitBook
public import RH.Prices.Sampling.FitTable

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit
variable {K S : Type} [Field K] {Ω : Type*}

open Menu Tropical.Units

namespace Book
variable (r : Book K S) (s : r.Packet) (bounds : r.Bounds s)

/-- Ignore a comparison until all of its alternatives are listed.
The remaining comparisons can be read directly from the packet. -/
def table : Table (s.1.1) where
  lo i := bounds.lo i.val
  hi i := bounds.hi i.val
  products i j k := decide (i.val*j.val = k.val)
  choices i := (s.2.1.filter (fun z => z.val.1 = i.val ∧ z.val.2 ⊆ s.1.1)).image
    (fun z => Finset.univ.filter fun v : s.1.1 => v.val ∈ z.val.2)

def decode (a : (r.table s bounds).Row) (i : Menu K S) :=
  if h : i ∈ s.1.1 then (a ⟨i,h⟩).val else 0

lemma shown (a : (r.table s bounds).Row) {i} (h : i ∈ s.1.1) :
    r.decode s bounds a i = (a ⟨i,h⟩).val := dite_eq_left h

theorem solvable (w : r.Works) : (r.table s bounds).answers.Nonempty := by
  obtain ⟨a,h⟩ := r.issue w s bounds
  let b : (r.table s bounds).Row := fun i => ⟨a i.val,Nat.lt_succ_of_le (h.cap _ i.property)⟩
  refine ⟨b,(Table.mem (r.table s bounds)).mpr ⟨fun i => h.low _ i.property,?_,?_⟩⟩
  · intro i t e
    obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp e
    obtain ⟨l,eq,sub⟩ := Finset.mem_filter.mp m
    have cert : r.ask s i.val z.val.2 := Finset.mem_image.mpr
      ⟨z,l,by rw [← eq]⟩
    obtain ⟨j,hj,v⟩ := h.anywhere _ i.property _ sub cert
    exact ⟨⟨j,sub hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,v⟩
  · intro i j k e
    have eq : i.val*j.val = k.val := of_decide_eq_true e
    have g := h.mul _ i.property _ j.property (eq.symm ▸ k.property)
    rw [eq] at g
    exact g

theorem checked {a : (r.table s bounds).Row} (e : a ∈ (r.table s bounds).answers) :
    r.answer s bounds (r.decode s bounds a) := by
  obtain ⟨lo,choice,mul⟩ := (Table.mem (r.table s bounds)).mp e
  constructor
  · intro i m
    rw [r.shown s bounds a m]
    exact lo ⟨i,m⟩
  · intro i m
    rw [r.shown s bounds a m]
    exact Nat.le_of_lt_succ (a ⟨i,m⟩).isLt
  · intro i h t sub z
    obtain ⟨v,m,q⟩ := Finset.mem_image.mp z
    change v.val = (i,t) at q
    have valid : v.val.1 = i ∧ v.val.2 ⊆ s.1.1 := by rw [q]; exact ⟨rfl,sub⟩
    have c := choice ⟨i,h⟩ (Finset.univ.filter fun b : s.1.1 => b.val ∈ v.val.2)
      (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨m,valid⟩,rfl⟩)
    obtain ⟨j,jt,u⟩ := c
    refine ⟨j.val,?_,?_⟩
    · have k := (Finset.mem_filter.mp jt).2
      rwa [q] at k
    rw [r.shown s bounds a h,r.shown s bounds a j.property]
    exact u
  · intro i h j k g
    rw [r.shown s bounds a h,r.shown s bounds a k,r.shown s bounds a g]
    exact mul ⟨i,h⟩ ⟨j,k⟩ ⟨_,g⟩ (decide_eq_true rfl)

lemma live (w : r.Works) : r.draft.NeBot := by
  constructor
  intro eq
  have d : ∀ᶠ _ in r.draft, False := by rw [eq];simp
  obtain ⟨s,z⟩ := (r.stages.mp d).exists
  obtain ⟨b⟩ := r.intervals w s
  obtain ⟨a,h⟩ := r.solvable s b w
  exact z b _ (r.checked s b h)

end Book
end ShortFit
end
