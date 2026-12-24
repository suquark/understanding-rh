module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Fractions.Radial
public import RH.Prices.Local.ApproxChart
public import Mathlib.Tactic.Module

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx
variable {A : Rows K I} {B : Rows K J} {o x z p q a b c e w : I} {u v r l : V} {t : ℝ}

/-- The site w at barycentric coordinates u is on the chord at radius
u.1+u.2. The sites at the ends of this chord are fixed across the tests. -/
def Mark (A : Rows K I) (o x z w : I) (u : V) : Prop :=
  u ∈ U ∧ ∃ a b, (A.sees fun d => Between d o x a (u.1+u.2)) ∧
    (A.sees fun d => Between d o z b (u.1+u.2)) ∧
    A.sees (fun d => Between d a b w (u.2/(u.1+u.2)))

lemma Mark.keep (g : Mark A o x z w u) {i : I → J} (k : Keeps A i B) :
    Mark B (i o) (i x) (i z) (i w) u := by
  obtain ⟨h,a,b,ax,bz,l⟩ := g
  exact ⟨h,_,_,k.between ax,k.between bz,k.between l⟩

lemma Mark.sub {D : Rows K I} (g : Mark A o x z w u) (sub : D.rows ≤ A.rows) :
    Mark D o x z w u := by
  obtain ⟨h,a,b,ax,bz,l⟩ := g
  exact ⟨h,a,b,ax.filter_mono sub,bz.filter_mono sub,l.filter_mono sub⟩

lemma ExactHalf.sub {D : Rows K I} (g : ExactHalf A o x z p q) (sub : D.rows ≤ A.rows) :
    ExactHalf D o x z p q :=
  ⟨g.left.filter_mono sub,g.right.filter_mono sub,g.chord.filter_mono sub⟩

lemma total_mem (h : u ∈ U) : u.1+u.2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨add_nonneg h.1 h.2.1,h.2.2⟩

lemma part_eq (h : u ∈ U) : u.2/(u.1+u.2)*(u.1+u.2) = u.2 := by
  rcases (total_mem h).1.eq_or_lt with s|s
  · rw [←s,mul_zero]; linarith only [h.1,h.2.1,s]
  exact div_mul_cancel₀ _ s.ne'

variable [Fintype I]

lemma parts (sh : Sharp A) (g : ExactHalf A o x z p q) (h : u ∈ U)
    (ha : A.sees fun d => Between d o x a (u.1+u.2))
    (hb : A.sees fun d => Between d o z b (u.1+u.2))
    (hw : A.sees fun d => Between d a b w (u.2/(u.1+u.2))) :
    A.sees fun d => d a w = u.2*d x z ∧ d w b = u.1*d x z := by
  filter_upwards [sh.radial g (total_mem h) ha hb,hw] with _ len r
  rw [r.1,r.2,len,←mul_assoc,part_eq h,sub_mul,one_mul,←mul_assoc,part_eq h]
  exact ⟨rfl,by ring⟩

lemma total_between (sh : Sharp A) (hu : u ∈ U) (hv : v ∈ U)
    (ht : t ∈ Set.Icc 0 1)
    (ha : A.sees fun d => Between d o x a (u.1+u.2))
    (hb : A.sees fun d => Between d o x b (v.1+v.2))
    (hc : A.sees fun d => Between d o x c ((mix t u v).1+(mix t u v).2)) :
    A.sees fun d => Between d a b c t := by
  apply sh.alongPart ha hb _ (total_mem hu) (total_mem hv) ht
  rw [show (1-t)*(u.1+u.2)+t*(v.1+v.2) = (mix t u v).1+(mix t u v).2 by
    change _ = (1-t)*u.1+t*v.1+((1-t)*u.2+t*v.2)
    ring]
  exact hc

end InsertRows
