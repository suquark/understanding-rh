module
public import RH.Prices.Fractions.MarkLines

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx
variable {A : Rows K I} {B : Rows K J} {o x z p q a b c e w : I} {u v r l : V} {t : ℝ}

abbrev Expanded (I J : Type) := ((I ⊕ J) ⊕ J) ⊕ J
abbrev anchor (j : Type) (i : I) : Expanded I j := .inl (.inl (.inl i))
abbrev dotAt (i : Type) (j : J) : Expanded i J := .inr j

/-- Insert the two radial endpoints and then the point on their chord.
The sites o,x,z may be different for different entries of the list. -/
theorem Rows.plot [Fintype I] [Nonempty I] [Fintype J] (A : Rows K I)
    (o x z : J → I) (u : J → V) (h : ∀ j, u j ∈ U) :
    ∃ B : Rows K (Expanded I J), Sharp B ∧ Keeps A (anchor J) B ∧
      ∀ j, Mark B (anchor J (o j)) (anchor J (x j)) (anchor J (z j)) (dotAt I j) (u j) := by
  let t (j) := (u j).1 + (u j).2
  have ht (j) : t j ∈ Set.Icc (0:ℝ) 1 := total_mem (h j)
  obtain ⟨B,_,ab,l⟩ := A.insertList o x t ht
  obtain ⟨C,_,bc,r⟩ := B.insertList (Sum.inl ∘ o) (Sum.inl ∘ z) t ht
  let f (j : J) : (I ⊕ J) ⊕ J := .inl (.inr j)
  let k (j : J) : (I ⊕ J) ⊕ J := .inr j
  obtain ⟨D,s,cd,w⟩ := C.insertList f k (fun j => (u j).2/t j) (fun j => ratio_bounds (h j))
  refine ⟨D,s,(ab.trans bc).trans cd,fun j => ⟨h j,.inl (f j),.inl (k j),?_,?_,?_⟩⟩
  · exact (bc.trans cd).between (a:=.inl (o j)) (b:=.inl (x j)) (c:=.inr j) (t:=t j)
      (l.mono fun _ m => m j)
  · exact cd.between (a:=.inl (.inl (o j))) (b:=.inl (.inl (z j))) (c:=.inr j) (t:=t j)
      (r.mono fun _ m => m j)
  · exact w.mono fun _ m => m j

lemma diagPart [Fintype I] (A : Rows K I) (a : I) (t : ℝ) :
    A.sees (fun d => Between d a a a t) := by
  filter_upwards [A.meaning] with d m
  simp only [Between,m.self,mul_zero,and_self]

/-- The original three sites are also positions in the coordinate triangle. -/
lemma vertices [Fintype I] (A : Rows K I) (o x z : I) :
    Mark A o x z o (0,0) ∧ Mark A o x z x (1,0) ∧ Mark A o x z z (0,1) := by
  refine ⟨⟨by norm_num [U],o,o,?_,?_,diagPart A _ _⟩,
    ⟨by norm_num [U],x,z,?_,?_,?_⟩,⟨by norm_num [U],x,z,?_,?_,?_⟩⟩ <;>
    filter_upwards [A.meaning] with d m <;> norm_num [Between,m.self]

lemma Mark.radius [Fintype I] (sh : Sharp A) (ma : Mark A o x z w u)
    {M : ℝ} (hx : A.sees fun d => d o x ≤ M) (hz : A.sees fun d => d o z ≤ M) :
    A.sees fun d => d o w ≤ M := by
  obtain ⟨hu,a,b,ax,bz,s⟩ := ma
  have ht := ratio_bounds hu
  have h := sh.joint ht (diagPart A o _) s
  filter_upwards [h,hx,hz,ax,bz,A.meaning] with d l r k i j m
  have cap := (total_mem hu).2
  have f := (mul_le_of_le_one_left (Rows.dNonneg m o x) cap).trans r
  have g := (mul_le_of_le_one_left (Rows.dNonneg m o z) cap).trans k
  rw [i.1,j.1] at l
  apply l.trans
  linarith only [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left g ht.1]

end InsertRows
