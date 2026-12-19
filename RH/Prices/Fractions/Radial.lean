module
public import RH.Prices.Fractions.Along

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable {A : Rows K I} {B : Rows K J} {o x z p q a b : I} {t : ℝ}

/-- The two half radii have a common scale on the third side. -/
structure ExactHalf (A : Rows K I) (o x z p q : I) : Prop where
  left : A.sees fun d => Between d o x p (1/2)
  right : A.sees fun d => Between d o z q (1/2)
  chord : A.sees fun d => d x z = 2*d p q

lemma ExactHalf.keep (g : ExactHalf A o x z p q) {i : I → J} (k : Keeps A i B) :
    ExactHalf B (i o) (i x) (i z) (i p) (i q) :=
  ⟨k.between g.left,k.between g.right,k.eq (fun d => d x z) (fun d => 2*d p q) g.chord⟩

variable [Fintype I]

/-- Convexity is exact on each pair of radii once it is exact at the
midpoint. Apply convexity again at the complementary fraction. -/
lemma Sharp.radial (sh : Sharp A) (g : ExactHalf A o x z p q)
    (ht : t ∈ Set.Icc 0 1) (ha : A.sees fun d => Between d o x a t)
    (hb : A.sees fun d => Between d o z b t) :
    A.sees (fun d => d a b = t*d x z) := by
  have hc : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hh : (1/2:ℝ) ∈ Set.Icc 0 1 := by norm_num
  let i : I → I ⊕ Bool := Sum.inl
  have lower : A.sees (fun d => t*d x z ≤ d a b) := by
    apply sh.force i (fun d => t*d x z) (fun d => d a b)
    intro C sub
    have : Nonempty I := ⟨o⟩
    obtain ⟨D,f,k,u⟩ := C.add (fun _ : Bool => o) (fun v => if v then z else x) hc
    have h : ExactHalf C o x z p q := ⟨g.left.filter_mono sub,g.right.filter_mono sub,
      g.chord.filter_mono sub⟩
    have pair := h.keep k
    have hx : D.sees fun d => Between d (i o) (i x) (.inr false) (1-t) :=
      u.mono fun _ w => w.1 false
    have hz : D.sees fun d => Between d (i o) (i z) (.inr true) (1-t) :=
      u.mono fun _ w => w.1 true
    have eq : (1/2:ℝ)=(1-1/2)*t+1/2*(1-t) := by ring
    have ax := f.alongPart (a:=i a) (k.between (ha.filter_mono sub))
      hx (c:=i p) (by rw [←eq];exact pair.left) ht hc hh
    have bz := f.alongPart (a:=i b) (k.between (hb.filter_mono sub))
      hz (c:=i q) (by rw [←eq];exact pair.right) ht hc hh
    refine ⟨D,k,?_⟩
    filter_upwards [f.joint hh ax bz,f.joint hc hx hz,pair.chord,D.meaning] with w r s e m
    rw [m.self,mul_zero,zero_add] at s
    change t*distTable w (i x) (i z) ≤ distTable w (i a) (i b)
    change distTable w (i x) (i z) = 2*distTable w (i p) (i q) at e
    linarith only [r,s,e]
  filter_upwards [lower,sh.joint ht ha hb,A.meaning] with w r s m
  rw [m.self,mul_zero,zero_add] at s
  exact le_antisymm s r

end InsertRows
