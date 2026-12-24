module
public import RH.Tensor.Comparison.Duality
import Mathlib.Tactic.Choose

@[expose] public noncomputable section
namespace TensorBlocks

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Pointwise Classical
variable {K S X Y : Type} [Field K]
variable {V : Set (Obj K S)} {n m k : ℕ} {L : Layout S X} {M : Layout S Y}
variable {u : X → K} {v : Y → K}

/-- Binary maps on a tensor product of n members of V. The joint kernel
is a product of site factors and takes values in {0,1}. -/
def ImageAt (V : Set (Obj K S)) (n : ℕ) (L : Layout S X) (u : X → K) : Prop :=
  ∃ (r : Raw K S), r.obj ∈ V^n ∧
    ∃ f : r.X × X → K, (r.lay.prod L).Pure f ∧
      (∀ z, f z = 0 ∨ f z = 1) ∧
      ∀ y, u y = ∑ᶠ x, r.val x * f (x,y)

/-- Each local factor may itself be taken binary. -/
lemma kernel_bits [Nonempty S] {f : X → K} (hf : L.Pure f)
    (bit : ∀ z, f z = 0 ∨ f z = 1) :
    ∃ (s : Finset S) (g : S → X → K), (∀ i, L.At i (g i)) ∧
    (∀ i x, g i x = 0 ∨ g i x = 1) ∧ ∀ x, f x = ∏ i ∈ s, g i x := by
  obtain ⟨s,c,g,hg,eq⟩ := hf
  by_cases h : c = 0
  · exact ⟨{Classical.arbitrary S},fun _ _ => 0,fun _ _ _ _ => rfl,
      fun _ _ => Or.inl rfl,fun x => by simp [eq,h]⟩
  refine ⟨s,fun i x => if g i x ≠ 0 then 1 else 0,?_,?_,?_⟩
  · intro i x y hxy
    simp only [hg i x y hxy]
  · intro i x; by_cases h : g i x = 0 <;> simp [h]
  · intro x
    have he : (∀ i ∈ s, g i x ≠ 0) ↔ f x ≠ 0 := by
      rw [eq,mul_ne_zero_iff,prod_ne_zero_iff]
      simp [h]
    simp only [prod_boole,he]
    rcases bit x with hx|hx <;> simp [hx]

lemma ImageAt.pull (h : ImageAt V n L u) {e : Y → X} (he : M.Local L e) :
    ImageAt V n M (u ∘ e) := by
  obtain ⟨r,hr,f,hf,hb,hu⟩ := h
  refine ⟨r,hr,fun p => f (p.1,e p.2),?_,fun p => hb _,fun y => hu (e y)⟩
  exact hf.pull (M:=r.lay.prod M) (f:=fun p => (p.1,e p.2)) fun s _ _ hp => ⟨hp.1,he s hp.2⟩

lemma ImageAt.prod (h : ImageAt V n L u) (h' : ImageAt V m M v) :
    ImageAt V (n+m) (L.prod M) (tmul u v) := by
  obtain ⟨r,hr,f,hf,hb,hu⟩ := h
  obtain ⟨s,hs,g,hg,hc,hv⟩ := h'
  let _ := Fintype.ofFinite r.X
  let _ := Fintype.ofFinite s.X
  refine ⟨r.prod s,by rw [Raw.prod_obj,pow_add]; exact Set.mul_mem_mul hr hs,
    fun p => f (p.1.1,p.2.1) * g (p.1.2,p.2.2),?_,?_,?_⟩
  · apply Layout.Pure.mul
    · exact hf.pull (M:=(r.prod s).lay.prod (L.prod M)) (f:=fun p => (p.1.1,p.2.1)) fun _ _ _ hp => ⟨hp.1.1,hp.2.1⟩
    · exact hg.pull (M:=(r.prod s).lay.prod (L.prod M)) (f:=fun p => (p.1.2,p.2.2)) fun _ _ _ hp => ⟨hp.1.2,hp.2.2⟩
  · intro p
    rcases hb (p.1.1,p.2.1) with a|a <;> rcases hc (p.1.2,p.2.2) with b|b <;> simp [a,b]
  · intro y
    change u y.1 * v y.2 = ∑ᶠ x : r.X × s.X, (r.val x.1 * s.val x.2) *
      (f (x.1,y.1) * g (x.2,y.2))
    rw [hu,hv]
    simp only [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma ImageAt.power (w : Fin k → X → K) (h : ∀ i, ImageAt V n L (w i)) :
    ImageAt V (k*n) (Layout.pi fun _ : Fin k => L) (tpi w) := by
  choose r hr f hf hb hw using h
  let _ (i : Fin k) := Fintype.ofFinite (r i).X
  refine ⟨Raw.pi r,?_,fun p => ∏ i, f i (p.1 i,p.2 i),?_,?_,?_⟩
  · rw [Raw.pi_obj,Nat.mul_comm,pow_mul]
    exact Set.mem_pow_iff_prod.mpr ⟨fun i => (r i).obj,hr,rfl⟩
  · apply Layout.pure_prod
    intro i _
    exact (hf i).pull (M:=(Raw.pi r).lay.prod (Layout.pi fun _ : Fin k => L)) (f:=fun p => (p.1 i,p.2 i)) fun _ _ _ hp => ⟨hp.1 i,hp.2 i⟩
  · intro p
    by_cases h : ∃ i, f i (p.1 i,p.2 i) = 0
    · obtain ⟨i,hi⟩ := h
      exact Or.inl (prod_eq_zero (mem_univ i) hi)
    · exact Or.inr (prod_eq_one fun i _ => (hb i _).resolve_left fun e => h ⟨i,e⟩)
  · intro y
    change (∏ i, w i (y i)) = ∑ᶠ x : ((i : Fin k) → (r i).X),
      (∏ i, (r i).val (x i)) * ∏ i, f i (x i,y i)
    simp only [hw,finsum_eq_sum_of_fintype,Fintype.prod_sum,prod_mul_distrib]

lemma ImageAt.select [Finite X] [DecidableEq X] (h : Live V)
    (n : ℕ) (L : Layout S X) (z : X) :
    ∃ a : K, a ≠ 0 ∧ ImageAt V n L (Pi.single z a) := by
  obtain ⟨o,ho,hne⟩ := h
  obtain ⟨t,rfl⟩ := o.exists_rep
  obtain ⟨i,hi⟩ : ∃ i, t.val i ≠ 0 := by
    by_contra! hc
    exact hne (Raw.obj_eq.mpr (.inr ⟨funext hc,rfl⟩))
  let r := t.power n
  let b : r.X := fun _ => i
  let _ := Fintype.ofFinite r.X
  let H := r.lay.prod L
  let f := fun p : r.X × X => if p = (b,z) then (1:K) else 0
  have hb : r.val b ≠ 0 := by
    change (∏ _ : Fin n, t.val i) ≠ 0
    exact prod_ne_zero_iff.mpr fun _ _ => hi
  refine ⟨_,hb,r,?_,f,?_,fun p => by unfold f; split <;> simp,?_⟩
  · rw [show r = t.power n by rfl,Raw.power_obj]
    exact Set.mem_pow_iff_prod.mpr ⟨fun _ => t.obj,fun _ => ho,by simp⟩
  · exact Layout.pure_eq (L:=H) (M:=H) (f:=id) (g:=fun _ => (b,z))
      H.local_id fun s _ _ _ => H.refl s _
  · intro y
    rw [finsum_eq_sum_of_fintype,sum_eq_single b]
    · by_cases hy : y = z <;> simp [f,hy]
    · intro a _ ha; simp [f,ha]
    · simp

end TensorBlocks
