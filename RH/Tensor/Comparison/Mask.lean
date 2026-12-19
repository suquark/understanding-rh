module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Labels
public import RH.Prices.Height.Powers

/-!
# Zero-one restrictions at the original sites

For a word of length n and a fixed packet alphabet, the number of
masks is at most (n+1)^d. The integer test keeps its original precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y : Type}

/-- Mask restriction, given by a pure integer 0/1 kernel. -/
def Mask (r s : Raw K S) : Prop :=
  ∃ k : r.X × s.X → ℤ, (r.lay.prod s.lay).Pure k ∧
    (∀ p, k p = 0 ∨ k p = 1) ∧
    ∀ j, s.val j = ∑ᶠ i, r.val i * (k (i,j) : K)

lemma Mask.res {r s : Raw K S} (h : Mask r s) : r.obj.Res s.obj :=
  let ⟨_,hk,_,e⟩ := h
  Obj.res_obj.mpr ⟨_,hk.hom (Int.castRingHom K),e⟩

section
variable {r s t u : Raw K S}

lemma Mask.tensor (h : Mask r s) (g : Mask t u) : Mask (r.prod t) (s.prod u) := by
  obtain ⟨k,hk,bk,ek⟩ := h
  obtain ⟨l,hl,bl,el⟩ := g
  let _ := Fintype.ofFinite r.X
  let _ := Fintype.ofFinite t.X
  refine ⟨fun p => k (p.1.1,p.2.1) * l (p.1.2,p.2.2),?_,?_,?_⟩
  · exact (hk.tmul hl).pull (M := (r.lay.prod t.lay).prod (s.lay.prod u.lay)) (f := fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      (fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩)
  · intro p
    rcases bk (p.1.1,p.2.1) with a|a <;> rcases bl (p.1.2,p.2.2) with b|b <;> simp [a,b]
  · rintro ⟨x,y⟩
    change s.val x * u.val y = ∑ᶠ p : r.X × t.X, r.val p.1 * t.val p.2 *
      ((k (p.1,x) * l (p.2,y) : ℤ) : K)
    rw [ek,el,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
        finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Int.cast_mul]
    ring

end

/-- All the columns are zero-one restrictions of the same input r.
Keep the exact scalar coefficients until the entire word is expanded. -/
def MaskSum (V : Set (Obj K S)) (n : ℕ) (y : Obj K S) (N : ℕ) : Prop :=
  ∃ r : Raw K S, r.obj ∈ V^n ∧ LinearRows (Mask r) y N

variable {V : Set (Obj K S)}

open TensorHeight

lemma MaskSum.times {i j a b N : ℕ} {x y : Obj K S}
    (h : MaskSum V i x a) (g : MaskSum V j y b) (bound : a*b ≤ N) :
    MaskSum V (i+j) (x*y) N := by
  obtain ⟨r,hr,u⟩ := h
  obtain ⟨s,hs,v⟩ := g
  refine ⟨r.prod s, ?_, u.times v (fun _ _ f g => f.tensor g) (by exact_mod_cast bound)⟩
  rw [Raw.prod_obj,pow_add]; exact Set.mul_mem_mul hr hs

def images (V : Set (Obj K S)) (n : ℕ) : Set (Obj K S) :=
  {x | ∃ a b : Raw K S, a.obj ∈ V^n ∧ b.obj = x ∧ Mask a b}

variable [Finite S]

lemma mask_block {m : ℕ} (r s : Raw K S) (h : r.obj.Res s.obj)
    (mem : r.obj ∈ V^m) (n : ℕ) :
    MaskSum V (m*n) (s.obj^n) ((n+1)^maskDegree (r.lay.prod s.lay)) := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨k,hk,e⟩ := (Layout.res_iff ..).mp (Obj.res_obj.mp h)
  let D := r.lay.prod s.lay
  let B := Counts D n
  obtain ⟨hB,pure,zeroone,expand⟩ := local_masks D n
  obtain ⟨c,sync⟩ := expand K k hk
  let mask (b : B) (z : (Fin n → r.X) × (Fin n → s.X)) :=
    countMask D n b (fun i => (z.1 i,z.2 i))
  have sync' (x : Fin n → r.X) (y : Fin n → s.X) :
      ∏ i, k (x i,y i) = ∑ b, c b * mask b (x,y) :=
    sync (fun i => (x i,y i))
  let t b y := ∑ x, tpow r.val n x * (mask b (x,y) : K)
  have sum (y) : tpow s.val n y = ∑ b, c b * t b y := by
    simp_rw [tpow_apply,e,Fintype.prod_sum, Finset.prod_mul_distrib, sync', Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [t, Finset.mul_sum,mul_left_comm]
  have masks (b) : Mask (r.power n) (Raw.of (s.lay.pow n) (t b)) := by
    refine ⟨mask b,(pure b).pull (fun _ _ _ h i => ⟨h.1 i,h.2 i⟩),fun _ => zeroone b _,?_⟩
    intro y
    rw [finsum_eq_sum_of_fintype]
  have source : (r.power n).obj ∈ V^(m*n) := by
    rw [Raw.power_obj,pow_mul]
    exact Set.pow_mem_pow mem
  exact ⟨r.power n,source,s.power n,B,inferInstance,t,c,Raw.power_obj ..,Nat.cast_le.mpr hB,sum,masks⟩

/-- Expand each distinct packet just once, at its multiplicity in the word.
The total degree depends only on the finite alphabet. -/
lemma mask_words {A : Alpha K S} (fa : A.Finite) (sub : A ⊆ Packets V) :
    ∃ d : ℕ, ∀ {n : ℕ} {y}, y ∈ Words A n → MaskSum V n y ((n+1)^d) := by
  induction A,fa using Set.Finite.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    intro n y h
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [words_zero,Set.mem_singleton_iff] at h
      subst y
      have eq := mask_block (V:=V) (m:=0) (Raw.one K S) (Raw.one K S) (.refl _) (by simp) 0
      simpa using eq
    · rw [words_empty hn] at h; exact h.elim
  | @insert p A _ _ ih =>
    obtain ⟨l,y⟩ := p
    obtain ⟨d,rest⟩ := ih ((Set.subset_insert ..).trans sub)
    obtain ⟨u,src,res⟩ := sub (Set.mem_insert (l,y) A)
    change u ∈ V^l at src
    change u.Res y at res
    obtain ⟨r,rfl⟩ := u.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    let a := maskDegree (r.lay.prod s.lay)
    refine ⟨a+d,?_⟩
    intro n z hz
    rw [← Set.singleton_union] at hz
    obtain ⟨i,j,rfl,v,hv,w,hw,rfl⟩ := word_union hz
    obtain ⟨k,hk,rfl,rfl⟩ := word_singleton hv
    apply (mask_block r s res src k).times (rest hw)
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
