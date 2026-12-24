module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Duality
public import RH.Prices.Height.Masks

/-!
# Zero-one restrictions at the original sites

Classifying the coordinate pairs by their counts writes a power of a fixed
restriction as a linear combination of polynomially many binary masks.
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

variable {V : Set (Obj K S)}

open TensorHeight

def images (V : Set (Obj K S)) (n : ℕ) : Set (Obj K S) :=
  {x | ∃ a b : Raw K S, a.obj ∈ V^n ∧ b.obj = x ∧ Mask a b}

/-- A positive length and the actual output of one binary mask. -/
def Ready (V : Set (Obj K S)) : Alpha K S :=
  {p | 0 < p.1 ∧ p.2 ∈ images V p.1}

lemma Ready.packets : Ready V ⊆ Packets V := by
  rintro ⟨m,y⟩ ⟨_,r,s,hr,e,h⟩
  exact ⟨r.obj,hr,by rw [← e]; exact h.res⟩

variable [Finite S]

lemma mask_block (r s : Raw K S) (h : r.obj.Res s.obj) (mem : r.obj ∈ V)
    {n : ℕ} (hn : 0 < n) {p : ℝ}
    (fee : (((n+1)^maskDegree (r.lay.prod s.lay):ℕ):ℝ) ≤ 2^p) :
    Single (Ready V) n (s.obj^n) p := by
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
  rw [← Raw.power_obj]
  refine Single.of_columns hn (s.lay.pow n) (tpow s.val n) t c sum ?_
    ((Nat.cast_le.mpr hB).trans fee)
  exact fun b => ⟨hn,r.power n,_,by rw [Raw.power_obj]; exact Set.pow_mem_pow mem,
    rfl,masks b⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
