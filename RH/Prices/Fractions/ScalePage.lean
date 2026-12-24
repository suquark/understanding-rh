module
public import RH.Prices.Fractions.ScaleBounds
public import RH.Prices.Fractions.Diagrams

/-! A triangle with three side bounds gives a uniform bound on its
marked segments. Comparison of parallel displacements is affine. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open CatLocal.Approx
open scoped Classical
namespace InsertRows
variable {K I : Type} [Field K] {A : Rows K I} {o x z p q : I}

variable [Fintype I] {a b c d e : I} {r s t u : V}

private lemma cap_segment (sh : Sharp A) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (p : A.sees fun D => Between D a b c t)
    (la : A.sees fun D => D e a ≤ 1) (lb : A.sees fun D => D e b ≤ 1) :
    A.sees fun D => D e c ≤ 1 := by
  filter_upwards [sh.joint ht (diagPart A e _) p,la,lb] with D h i j
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left i (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left j ht.1)).trans_eq (by ring))

private lemma cap_mark (sh : Sharp A) (m : Mark A o x z a u)
    (h : A.sees fun D => D e o ≤ 1) (i : A.sees fun D => D e x ≤ 1)
    (j : A.sees fun D => D e z ≤ 1) : A.sees fun D => D e a ≤ 1 := by
  obtain ⟨hu,_,_,l,r,mid⟩ := m
  exact cap_segment sh (ratio_bounds hu) mid (cap_segment sh (total_mem hu) l h i)
    (cap_segment sh (total_mem hu) r h j)

private lemma cap_rev (h : A.sees fun D => D a b ≤ 1) : A.sees fun D => D b a ≤ 1 := by
  filter_upwards [h,A.meaning] with _ l m
  exact (m.comm b a).trans_le l

lemma Mark.unit_bound (sh : Sharp A) (ma : Mark A o x z a r) (mb : Mark A o x z b s)
    (h : A.sees fun D => D o x ≤ 1) (i : A.sees fun D => D o z ≤ 1)
    (j : A.sees fun D => D x z ≤ 1) : A.sees fun D => D a b ≤ 1 := by
  have diag (w : I) : A.sees fun D => D w w ≤ 1 :=
    A.meaning.mono fun _ m => (m.self w).trans_le zero_le_one
  exact cap_mark sh mb (cap_rev (cap_mark sh ma (diag _) h i))
    (cap_rev (cap_mark sh ma (cap_rev h) (diag _) j))
    (cap_rev (cap_mark sh ma (cap_rev i) (cap_rev j) (diag _)))

namespace Diagram

variable (B : Diagram A o z (fun _ : Unit => x))
def distance (d : Distance (Board I Unit)) : Distance V :=
  view o z (fun _ : Unit => x) () d

lemma unit_bound (l : A.sees fun D => D o x ≤ 1) (h : A.sees fun D => D o z ≤ 1)
    (j : A.sees fun D => D x z ≤ 1) (hr : r ∈ U) (hs : s ∈ U) :
    ∀ᶠ d in B.tests, distance (o:=o) (z:=z) (x:=x) d r s ≤ 1 := by
  apply B.holds.mpr
  filter_upwards [eventually_ge_atTop ({r,s} : Finset V)] with E k
  exact Mark.unit_bound (B.sharp E)
    (B.has E () r (k (by simp)) hr) (B.has E () s (k (by simp)) hs)
    ((B.keep E).le (fun D => D o x) (fun _ => 1) l)
    ((B.keep E).le (fun D => D o z) (fun _ => 1) h)
    ((B.keep E).le (fun D => D x z) (fun _ => 1) j)

lemma segment (half : ExactHalf A o x z p q) (hr : r ∈ U) (hs : s ∈ U)
    (ht : t ∈ U) (hu : u ∈ U) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    (eq : s-r = v • (u-t)) :
    ∀ᶠ d in B.tests, distance (o:=o) (z:=z) (x:=x) d r s =
      v * distance (o:=o) (z:=z) (x:=x) d t u := by
  have pass {a b c e : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (he : e ∈ U)
      {k : ℝ} (hk : k ∈ Set.Icc (0:ℝ) 1) (h : b-a = k • (e-c)) :
      ∀ᶠ d in B.tests, distance (o:=o) (z:=z) (x:=x) d a b ≤
        k * distance (o:=o) (z:=z) (x:=x) d c e := by
    apply B.holds.mpr
    filter_upwards [eventually_ge_atTop ({a,b,c,e} : Finset V)] with E hE
    exact (B.sharp E).parallelMarks (half.keep (B.keep E))
      (B.has E () a (hE (by simp)) ha) (B.has E () b (hE (by simp)) hb)
      (B.has E () c (hE (by simp)) hc) (B.has E () e (hE (by simp)) he) hk h
  have hm := inside ht hu hv
  have hi := pass ht hm hr hs (k:=1) ⟨zero_le_one,le_rfl⟩
    (by rw [one_smul,eq];unfold mix;module)
  have lo := pass hm hu ht hu (k:=1-v) ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
    (by unfold mix;module)
  filter_upwards [B.metric,pass hr hs ht hu hv eq,hi,lo] with w m top l i
  have d : IsPseudo (distance (o:=o) (x:=x) (z:=z) w) :=
    onList m (site o z (fun _ : Unit => x) ())
  exact le_antisymm top (by linarith only [d.triangle t (mix v t u) u,l,i])

end Diagram
end InsertRows
end
