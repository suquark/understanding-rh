module
public import RH.Prices.Fractions.Marks

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx
variable {A : Rows K I} {B : Rows K J} {o x z p q a b c e w : I} {u v r l : V} {t : ℝ}

variable [Fintype I]

/-- On a prescribed radial chord, upper bounds on the two parts sum
to exactly the full length. Thus the inserted point lies on that chord. -/
lemma sameMark (sh : Sharp A) (g : ExactHalf A o x z p q) (ht : t ∈ Set.Icc 0 1)
    (ma : Mark A o x z a u) (mb : Mark A o x z b v) (mc : Mark A o x z c (mix t u v))
    (r : A.sees fun d => Between d a b w t) :
    A.sees (fun d => d w c = 0) := by
  obtain ⟨hu,a₁,a₂,l₁,l₂,fa⟩ := ma
  obtain ⟨hv,b₁,b₂,m₁,m₂,fb⟩ := mb
  obtain ⟨hf,c₁,c₂,n₁,n₂,fc⟩ := mc
  have left := sh.joint ht (total_between sh hu hv ht l₁ m₁ n₁) r
  have right := sh.joint ht r (total_between sh hu hv ht l₂ m₂ n₂)
  apply same sh (ratio_bounds hf) _ fc
  filter_upwards [left,right,parts sh g hu l₁ l₂ fa,parts sh g hv m₁ m₂ fb,
    parts sh g hf n₁ n₂ fc,fc,A.meaning] with d f k i j l s m
  have x₁ : distTable d c₁ w ≤ distTable d c₁ c := by
    rw [i.1,j.1] at f
    rw [l.1]
    change _ ≤ ((1-t)*u.2+t*v.2)*distTable d x z
    linarith only [f]
  have x₂ : distTable d w c₂ ≤ distTable d c c₂ := by
    rw [i.2,j.2] at k
    rw [l.2]
    change _ ≤ ((1-t)*u.1+t*v.1)*distTable d x z
    linarith only [k]
  constructor <;> linarith only [x₁,x₂,s.1,s.2,m.triangle c₁ w c₂]

lemma markUpper (sh : Sharp A) (g : ExactHalf A o x z p q) (ht : t ∈ Set.Icc 0 1)
    (ma : Mark A o x z a u) (mb : Mark A o x z b v) (mc : Mark A o x z c (mix t u v)) :
    A.sees (fun d => d a c ≤ t*d a b) := by
  apply sh.force some (fun d => d a c) (fun d => t*d a b)
  intro B sub
  obtain ⟨C,f,k,h⟩ := B.oneMore a b ht
  have e := sameMark f ((g.sub sub).keep k) ht ((ma.sub sub).keep k)
    ((mb.sub sub).keep k) ((mc.sub sub).keep k) h
  refine ⟨C,k,?_⟩
  filter_upwards [e,h,C.meaning] with _ l m n
  have r := n.triangle (some a) none (some c)
  rw [l,add_zero,m.1] at r
  exact r

lemma Sharp.onLine (sh : Sharp A) (g : ExactHalf A o x z p q) (ht : t ∈ Set.Icc 0 1)
    (ma : Mark A o x z a u) (mb : Mark A o x z b v) (mc : Mark A o x z c (mix t u v)) :
    A.sees (fun d => Between d a b c t) := by
  have hs : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have eq : mix (1-t) v u = mix t u v := by unfold mix; module
  have m := markUpper sh g hs mb ma (c:=c) (by rw [eq];exact mc)
  filter_upwards [markUpper sh g ht ma mb mc,m,A.meaning] with _ h k d
  rw [d.comm b c,d.comm b a] at k
  constructor <;> linarith only [h,k,d.triangle a c b]

end InsertRows
