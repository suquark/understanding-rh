module
public import RH.Coefficients.FiniteCuts.Splitting.LinearCuts
public import RH.Coefficients.FiniteCuts.Splitting.Simultaneous

/-! Ordinary polynomial operations and linear cuts. A proof fixes one
finite prefix, before any margin or location is specified. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Tables
open MvPolynomial Scene

variable {R L X J : Type} [CommRing R] [Fintype L] [Encodable L] [Encodable J]
    {T : Catalogue R L X} {p m a b : ℕ} {S U : Scene T}
variable {lines : J → Line} {z : ℕ → S.Val} {n : ℕ}
variable {x y : Form R L} {A B C D : LimitSet}

def Proves (T : Catalogue R L X) (p m : ℕ) (lines : J → Line) (a : ℕ)
    (x : Form R L) (A : LimitSet) : Prop :=
  ∃ n : ℕ, ∀ (S : Scene T) (z : ℕ → S.Val), Ready S p m lines z n →
    S.Valid p a (valAt z x) A

omit [Fintype L] [Encodable L] in
theorem labels (z : ℕ → S.Val) (x : L → R) :
    valAt z (MvPolynomial.C x) = S.old x := by
  funext q
  simp only [valAt,evaluate,aevalTower_C,Scene.old,coeffAt_apply]

namespace Proves

theorem beginAt {f : L → R} (h : Stable T p a f A) :
    Proves T p m lines a (MvPolynomial.C f) A := by
  refine ⟨0,fun S z _ => ?_⟩
  rw [labels]
  exact Scene.enter S h

theorem finish {f : L → R} (h : Proves T p m lines a (MvPolynomial.C f) A) :
    Stable T p a f A := by
  obtain ⟨n,h⟩ := h
  obtain ⟨S,z,r⟩ := supply T p m lines n
  have v := h S z r
  rw [labels] at v
  exact v.finish

theorem add (h : Proves T p m lines a x A) (k : Proves T p m lines a y B) :
    Proves T p m lines a (x+y) (fun t => A t ∪ B t) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨k,h'⟩ := k
  refine ⟨max n k,fun S z r => ?_⟩
  rw [show valAt z (x+y) = valAt z x + valAt z y from funext fun q => map_add (evaluate z q) x y]
  exact (h S z (r.previous (le_max_left _ _))).add (h' S z (r.previous (le_max_right _ _)))

theorem meet (h : Proves T p m lines a x A) (k : Proves T p m lines a x B) :
    Proves T p m lines a x (fun t => A t ∩ B t) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨k,h'⟩ := k
  exact ⟨max n k,fun S z r =>
    (h S z (r.previous (le_max_left _ _))).meet (h' S z (r.previous (le_max_right _ _)))⟩

theorem product (ax : Proves T p m lines (a+b) x A) (ay : Proves T p m lines (a+b) y B)
    (lx : Proves T p m lines a x C) (ly : Proves T p m lines b y D) :
    Proves T p m lines (a+b) (x*y) (prodSet A B C D) := by
  obtain ⟨u,h⟩ := ax
  obtain ⟨v,k⟩ := ay
  obtain ⟨w,l⟩ := lx
  obtain ⟨j,q⟩ := ly
  refine ⟨max (max u v) (max w j),fun S z r => ?_⟩
  rw [show valAt z (x*y) = valAt z x * valAt z y from funext fun t => map_mul (evaluate z t) x y]
  exact (h S z (r.previous (by omega))).product (k S z (r.previous (by omega)))
    (l S z (r.previous (by omega))) (q S z (r.previous (by omega)))

theorem cut (h : Proves T p m lines a x A) (c : J) (ha : a ≤ m) :
    Proves T p m lines a (takeLeft R L c x) (fun t => A t ∩ (lines c).lo t) ∧
    Proves T p m lines a (takeRight R L c x) (fun t => A t ∩ (lines c).hi t) := by
  obtain ⟨n,h⟩ := h
  let N := max n (need c x)
  have both (S : Scene T) (z : ℕ → S.Val) (r : Ready S p m lines z N) :=
    (r.query c x (le_max_right _ _)).filter ha (h S z (r.previous (le_max_left _ _)))
  exact ⟨⟨N,fun S z r => (both S z r).1⟩,⟨N,fun S z r => (both S z r).2⟩⟩

theorem bottom (x : Form R L) : Proves T p m lines 0 x (fun _ => ∅) := by
  refine ⟨0,fun S z r => ⟨centered r.centered x,?_⟩⟩
  have hh : Poly (fun _ : Frame => False) := ⟨∅,by simp [valid]⟩
  exact ⟨⟨_,hh,fun _ => rfl⟩,fun _ => (On.const Tag.bottom).can⟩

theorem lower (h : Proves T p m lines a x A) (ba : b ≤ a) :
    Proves T p m lines b x A := by
  obtain ⟨n,h⟩ := h
  refine ⟨n,fun S z r => ?_⟩
  obtain ⟨tap,M,f⟩ := h S z r
  refine ⟨tap,M,fun q => ?_⟩
  apply (f q).map
  intro Y U i ok
  exact On.lower ok ba

theorem smul (h : Proves T p m lines a x A) (c : R) :
    Proves T p m lines a (c • x) A := by
  obtain ⟨n,h⟩ := h
  refine ⟨n,fun S z r => ?_⟩
  obtain ⟨_,M,f⟩ := h S z r
  refine ⟨centered r.centered _,M,fun q => ?_⟩
  apply (f q).map
  intro Y U i ok
  have eq : valAt z (c • x) q = c • valAt z x q := map_smul (evaluate z q) c x
  change On U _ _ _ _ (Signal.rename i (valAt z (c • x) q))
  rw [eq,map_smul]
  exact On.smul ok c

theorem dvd (h : (p : Form R L) ∣ x) : Proves T p m lines a x (fun _ => ∅) := by
  refine ⟨0,fun S z r => ⟨centered r.centered x,?_⟩⟩
  have hh : Poly (fun _ : Frame => False) := ⟨∅,by simp [valid]⟩
  refine ⟨⟨_,hh,fun _ => rfl⟩,fun q => On.can (.const (.dvd ?_))⟩
  simpa only [valAt,map_natCast] using map_dvd (evaluate z q) h

theorem congr (h : Proves T p m lines a x A) (hy : (p : Form R L) ∣ y-x) :
    Proves T p m lines a y A := by
  have k := (dvd (T:=T) (m:=m) (lines:=lines) (a:=a) hy).add h
  simpa only [sub_add_cancel,Set.empty_union] using k

theorem program {f : L → R} (h : Proves T p m lines a (MvPolynomial.C f) A)
    {s : Plane →ₗ[ℝ] ℝ} {l r : ℝ} (hl : 0 < l) (hr : l ≤ r)
    (ok : clearOf A (Icc l r) s) : Secured T p a f s (Icc l r) :=
  h.finish.band hl hr ok




end Proves
end Tables
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
