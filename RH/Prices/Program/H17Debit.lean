module
public import RH.Prices.Program.H17Push
public import RH.Geometry.Sharing.Bounds.PaperBinary

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

variable {v : FinPlace K} {G : Filter (Money K)} {A B : Type} [Finite A] [Finite B]
    {r s : Cost K} {x y z : Obj K S} {Z : Kit K}

def price (S : Finset Plane) (p : Money K) := p (Width.tag K S Bool) * log 2

def acts (Z : Kit K) (v : FinPlace K) (x y z : Obj K S) (c : Cost K) :=
  ∀ {G : Filter (Money K)}, G ≤ paper Z → ∀ t : Obj K S,
    ∀ {r s : Cost K}, Credit G v (y*t) r → Credit G v (z*t) s →
      Credit G v (x*t) (fun p => max (r p) (s p) + c p)

lemma binary (Z : Kit K) (v : FinPlace K) (L : Layout S A) (T V : A → K) :
    acts Z v (Raw.of L (T+V)).obj (Raw.of L T).obj (Raw.of L V).obj (price S) := by
  intro G base t r s h k
  obtain ⟨@⟨B,_,M,W⟩,rfl⟩ := t.exists_rep
  let N := L.prod M
  apply adapt (L:=N) (T:=tmul (T+V) W)
  obtain ⟨C,f⟩ := h _ N (tmul T W) rfl
  obtain ⟨D,g⟩ := k _ N (tmul V W) rfl
  let L' := N.map Subtype.val
  have cover : L'.supp ⊆ S := by
    rw [show L'.supp = _ from Layout.supp_map N Subtype.val]
    rintro _ ⟨j,_,rfl⟩
    exact j.property
  have both (U : C) (F : D) : ∀ᶠ p in G, U.val + F.val ≠ 0 →
      (U.val ≠ 0 ∧ height (Raw.of N (U.val+F.val)).obj p ≤ height (Raw.of N U.val).obj p + price S p) ∨
      (F.val ≠ 0 ∧ height (Raw.of N (U.val+F.val)).obj p ≤ height (Raw.of N F.val).obj p + price S p) := by
    by_cases nz : U.val + F.val ≠ 0
    · let Q (i : Bool) := if i then F.val else U.val
      have eq : ∑ i, Q i = U.val + F.val := by simp [Q,add_comm]
      filter_upwards [(Width.binary Z L' cover Q (eq ▸ nz)).filter_mono base] with p ⟨j,n,b⟩
      intro _
      rw [eq] at b
      have le := mul_le_mul_of_nonneg_right b HeightCount.log_pos.le
      rw [add_mul] at le
      cases j
      · exact Or.inl ⟨n,le⟩
      · exact Or.inr ⟨n,le⟩
    exact Eventually.of_forall fun _ a => (nz a).elim
  refine ⟨(C ×ˢ D).image (fun u => u.1+u.2),?_⟩
  filter_upwards [f,g,eventually_all.mpr (fun u => eventually_all.mpr (both u))] with
    p first second ok q
  obtain ⟨U,uc,hu,bu⟩ := first q
  obtain ⟨F,fd,hf,bf⟩ := second q
  refine ⟨U+F,Finset.mem_image.mpr ⟨(U,F),Finset.mem_product.mpr ⟨uc,fd⟩,rfl⟩,?_,?_⟩
  · intro i
    have l := max_le (hu i) (hf i)
    have d := (v.reading.map_add _ _).trans l
    rw [show tmul (T+V) W i - (U+F) i =
      (tmul T W i - U i) + (tmul V W i - F i) by simp [add_mul]; ring]
    exact d
  intro nz
  rcases ok ⟨U,uc⟩ ⟨F,fd⟩ nz with ⟨n,b⟩|⟨n,b⟩
  · linarith only [b,bu n,le_max_left (r p) (s p)]
  · linarith only [b,bf n,le_max_right (r p) (s p)]

/-- Apply a bounded pure kernel directly to every candidate correction,
leaving the common auxiliary tensor alone. -/
lemma kernel {A : Type} (Z : Kit K) (v : FinPlace K) [Fintype A]
    (L : Layout S A) (M : Layout S B) (T : A → K) (f : A × B → K)
    (hf : (L.prod M).Pure f) (hi : ∀ i, v.reading (f i) ≤ 1) :
    let x := (Raw.of L T).obj
    acts Z v (Raw.of M (fun b => ∑ i, T i * f (i,b))).obj x x (fun _ => 0) := by
  intro x G base t r s h _
  obtain ⟨@⟨I,_,N,W⟩,rfl⟩ := t.exists_rep
  let F (U : A × I → K) (b : B × I) := ∑ i, U (i,b.2) * f (i,b.1)
  apply adapt (L:=M.prod N) (T:=tmul (fun b => ∑ i, T i * f (i,b)) W)
  obtain ⟨C,g⟩ := h _ (L.prod N) (tmul T W) rfl
  have valid (U : C) : ∀ᶠ p in G,
      height (Raw.of (M.prod N) (F U)).obj p ≤ height (Raw.of (L.prod N) U.val).obj p := by
    have res : (Raw.of (L.prod N) U.val).obj.Res (Raw.of (M.prod N) (F U)).obj := by
      apply Obj.res_obj.mpr
      exact Layout.res_pull_contract (L := L.prod N) (M := M.prod N) (N := L) U.val
        (f := fun t => (t.2,t.1.2))
        (g := fun t => f (t.2,t.1.1)) (fun _ _ _ h => ⟨h.2,h.1.2⟩)
        (hf.pull (M := (M.prod N).prod L) (f := fun t => (t.2,t.1.1)) (fun _ _ _ h => ⟨h.2,h.1.1⟩))
    filter_upwards [(paper_res Z (res.map Subtype.val)).filter_mono base] with p h
    exact mul_le_mul_of_nonneg_right h HeightCount.log_pos.le
  refine ⟨C.image F,?_⟩
  filter_upwards [g,eventually_all.mpr valid] with p win ok q
  obtain ⟨U,u,hu,bu⟩ := win q
  refine ⟨_,Finset.mem_image_of_mem _ u,?_,?_⟩
  · intro i
    rw [show tmul (fun b => ∑ j, T j * f (j,b)) W i - F U i =
        ∑ j, (tmul T W (j,i.2) - U (j,i.2)) * f (j,i.1) by
      simp [F,Finset.sum_mul,Finset.sum_sub_distrib,sub_mul,mul_right_comm (T _) _ (W _)]]
    generalize (Finset.univ : Finset A) = e
    induction e using Finset.induction_on with
    | empty => simp
    | insert j e h ih =>
      rw [Finset.sum_insert h]
      apply (v.reading.map_add _ _).trans
      rw [map_mul]
      exact max_le ((mul_le_mul' (hu _) (hi _)).trans_eq (mul_one _)) ih
  intro nz
  have hU : U ≠ 0 := fun e => nz (by funext i; simp [F,e])
  rw [add_zero]
  exact (add_le_add_left (ok ⟨_,u⟩) _).trans ((bu hU).trans (le_max_left ..))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
