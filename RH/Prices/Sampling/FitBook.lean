module
public import RH.Prices.Sampling.FitLocal

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit
variable {K S : Type} [Field K] {Ω : Type*}

open Menu Tropical.Units

structure Book (K S : Type) [Field K] where
  mark : Menu K S → Prop
  fee : Menu K S → ℝ
  minimum : Menu K S → ℝ

namespace Book

variable (r : Book K S)

/-- The reference C can be one target or the product of all tensors
whose prices must stay fixed. The loss does not grow with the power. -/
def Works : Prop :=
  ∀ s : Finset (Menu K S), ∃ (D : Menu K S → ℝ → Prop) (loss : ℝ)
    (C : Menu K S) (w : ℝ), (∀ i, 0 ≤ r.fee i) ∧
    Tropical.Budget Cert D ∧ (∀ i ∈ s, D i (r.fee i)) ∧
    (∀ i ∈ s, r.mark i → ∃ u b, Cert C (i*u) ∧ D u b ∧ b + r.minimum i ≤ w) ∧
    ∀ n : ℕ, ∀ b, D (C^n) b → w*n ≤ b + loss

/-- The finite list of submitted comparisons carries the proof of each
entry. No test for membership in the ambient relation is required. -/
abbrev Test (K S : Type) [Field K] :=
  {z : Menu K S × Finset (Menu K S) // Allowed z.1 z.2}

/-- The caller lists the menus, the entries with a lower bound
and the comparisons. The precision is the denominator minus one. -/
abbrev Packet :=
  (Finset (Menu K S) × Finset {i // r.mark i}) × Finset (Test K S) × ℕ

def ask (s : r.Packet) (i : Menu K S) (t : Finset (Menu K S)) :=
  (i,t) ∈ s.2.1.image Subtype.val

/-- Give the solver two integers per listed item. At scale L = s.2.2 + 1,
round outwards with at most two units of error. Only a positive lower bound
needs a certificate. Its accuracy matters only if explicitly requested. -/
structure Bounds (s : r.Packet) where
  lo : Menu K S → ℕ
  hi : Menu K S → ℕ
  cap : ∀ i ∈ s.1.1, ((s.2.2:ℝ)+1)*r.fee i ≤ hi i
  top : ∀ i ∈ s.1.1, (hi i:ℝ) ≤ ((s.2.2:ℝ)+1)*r.fee i + 2
  low : ∀ i ∈ s.1.1, 0 < lo i → r.mark i ∧ (lo i:ℝ) ≤ ((s.2.2:ℝ)+1)*r.minimum i
  base : ∀ i ∈ s.1.2, ((s.2.2:ℝ)+1)*r.minimum i.val ≤ lo i.val + 2

def answer (s : r.Packet) (b : r.Bounds s) (a : Menu K S → ℕ) :=
  Row s.1.1 b.lo b.hi (r.ask s) a

/-- For the limit proof, rational enclosures at distance less than one
suffice. The finite search itself accepts every supplied pair of bounds. -/
lemma intervals (w : r.Works) (s : r.Packet) : Nonempty (r.Bounds s) := by
  let L : ℝ := (s.2.2:ℝ)+1
  obtain ⟨_,_,_,_,nn,_⟩ := w ∅
  choose u ul uh using fun i => exists_rat_btwn (lt_add_one (L*r.fee i))
  choose v vl vh using fun i => exists_rat_btwn (sub_one_lt (L*r.minimum i))
  let wanted := s.1.2.image Subtype.val
  refine ⟨⟨fun i => if i ∈ wanted then ⌊v i⌋₊ else 0,fun i => ⌈u i⌉₊,?_,?_,?_,?_⟩⟩
  · exact fun i _ => (ul i).le.trans (by exact_mod_cast Nat.le_ceil (u i))
  · intro i _
    have p : 0 ≤ (u i:ℝ) := (mul_nonneg (by unfold L; positivity) (nn i)).trans (ul i).le
    have g : (⌈u i⌉₊:ℝ) < (u i:ℝ) + 1 := by
      exact_mod_cast Nat.ceil_lt_add_one (show 0 ≤ u i by exact_mod_cast p)
    change (⌈u i⌉₊:ℝ) ≤ L*r.fee i + 2
    linarith only [g,uh i]
  · intro i _ p
    split at p
    · next m =>
      rw [ite_eq_left m]
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp m
      refine ⟨a.property,le_trans ?_ (vh _).le⟩
      exact_mod_cast Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp p))
    · exact absurd p (lt_irrefl _)
  · intro i m
    rw [ite_eq_left (show i.val ∈ wanted from Finset.mem_image_of_mem _ m)]
    have h : (v i.val:ℝ) < (⌊v i.val⌋₊:ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one (v i.val)
    change L*r.minimum i.val ≤ (⌊v i.val⌋₊:ℝ) + 2
    linarith only [h,vl i.val]

lemma issue (w : r.Works) (s : r.Packet) (b : r.Bounds s) : ∃ a, r.answer s b a := by
  obtain ⟨D,loss,C,p,_,hd,given,take,safe⟩ := w s.1.1
  let L := (s.2.2 : ℝ)+1
  have pos : 0 < L := by unfold L; positivity
  let cost := Tropical.Units.energy s.1.1 b.hi
  let k := cost + ⌈2 * L * loss⌉₊ + 1
  have large : (cost:ℝ) + 2 * L * loss < k := by
    unfold k
    push_cast
    linarith only [Nat.le_ceil (2 * L * loss)]
  unfold answer
  refine Tropical.Units.keep (C:=C) (w:=p) Cert.laws hd r.fee s.1.1 given L pos
    b.cap ?_ ?_ loss k large (safe _)
  · intro i hi h
    obtain ⟨m,le⟩ := b.low i hi h
    obtain ⟨u,b,e,v,f⟩ := take i hi m
    refine ⟨u,b,e,v,?_⟩
    exact (add_le_add_right le _).trans (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left f pos.le)
  · intro i hi t ht h
    obtain ⟨⟨⟨x,y⟩,p⟩,_,e⟩ := Finset.mem_image.mp h
    change (x,y) = (i,t) at e
    cases e
    exact p

def draft : Filter (Obj K S → ℝ) :=
  Filter.bind (atTop : Filter (r.Packet)) fun s =>
    principal {v | ∃ b a, r.answer s b a ∧ v = read s.2.2 a}

lemma stages {P : (Obj K S → ℝ) → Prop} :
    (∀ᶠ v in r.draft, P v) ↔
    ∀ᶠ s : r.Packet in atTop, ∀ b a, r.answer s b a → P (read s.2.2 a) := by
  simp only [draft,eventually_bind,eventually_principal,Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.mono fun _ H b a ha => H _ ⟨b,a,ha,rfl⟩
  · exact fun h => h.mono fun _ H _ ⟨b,a,ha,eq⟩ => eq.symm ▸ H b a ha

end Book
end ShortFit
end
