import RH.Prices.Fractions.ConvexRows
import RH.Geometry.Reflection.Rows.Widths
import RH.Geometry.Reflection.Rows.Plane
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
variable {K S : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open FiniteMirror.CheckShape
variable {X : Type} [Fintype X] [DecidableEq X] {F : Filter (Obj K X → ℝ)}

def Reads (d : Distance X) (f : Plane → X) (A : Finset Plane) :=
  ∀ x ∈ A, ∀ y ∈ A, d (f x) (f y) = dist x y

lemma read_pairs (law : Sheet F id) (f : Plane → X) (A : Finset Plane)
    (r : ∀ᶠ p in F, ∀ Z ∈ pairs A, width p (Z.image f) = Flat.width Z) :
    ∀ᶠ p in F, Reads (distTable p) f A := by
  filter_upwards [r,eventually_all.mpr fun x => eventually_all.mpr fun y => pair law x y]
    with p a b x hx y hy
  have m : ({x,y} : Finset Plane) ∈ pairs A :=
    Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
  simpa only [Finset.image_insert,Finset.image_singleton,b,Flat.Cap.width_pair] using a _ m

omit [Fintype X] [DecidableEq X] in
lemma center_between {d : Distance X} {f : Plane → X} {x : Plane}
    (r : Reads d f {tip,center x,x}) :
    Between d (f tip) (f x) (f (center x)) (1/2) := by
  have a := r tip (by simp) (center x) (by simp)
  have b := r (center x) (by simp) x (by simp)
  have c := r tip (by simp) x (by simp)
  constructor <;> linarith only [a,b,c,(bisect x).1,(bisect x).2]

omit [DecidableEq X] in
lemma midpoint [F.NeBot] (law : Sheet F id) (cap : Bounded F) (st : Settled F id)
    {a b c x y : X}
    (h : ∀ᶠ p in F, Between (distTable p) a b c (1/2))
    (j : ∀ᶠ p in F, Between (distTable p) a x y (1/2)) :
    ∀ᶠ p in F, 2 * distTable p c y ≤ distTable p b x := by
  let A : Rows K X := ⟨F,inferInstance,law,cap⟩
  have s : Sharp A := sharp_of_settled st
  have e := Sharp.joint s (a:=a) (b:=b) (c:=c) (x:=a) (y:=x) (z:=y)
    (t:=1/2) (by constructor <;> norm_num) h j
  filter_upwards [e,Unfixed.pseudo law] with p u d
  linarith only [u,d.self a]

set_option maxHeartbeats 1200000 in
omit [DecidableEq X] in
lemma reflected_midpoint [F.NeBot] (law : Sheet F id) (cap : Bounded F) (st : Settled F id)
    (f g : Plane → X) {V : Finset Plane}
    (zero : f 0 = g 0) (same : f (ax (-1/2)) = g (ax (-1/2)))
    (pin : ∀ᶠ p in F, distTable p (f tip) (f 0) + distTable p (g 0) (g tip)
      ≤ distTable p (f tip) (g tip))
    (lf : ∀ᶠ p in F, ∀ Z ∈ groups V, Reads (distTable p) f Z)
    (lg : ∀ᶠ p in F, ∀ Z ∈ rays, Reads (distTable p) g Z) :
    ∀ᶠ p in F, Between (distTable p) (f tip) (g revealSite) (f (ax (-1/2))) (1/2) := by
  let H := ax (-1/2)
  have calc1 : dist tip 0 = 1 ∧ dist tip H = dist 0 (center revealSite) ∧
      dist H revealSite = dist 0 (center revealSite) := by
    norm_num [tip,H,ax,revealSite,center,dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  obtain ⟨one,ha,hb⟩ := calc1
  have mo : ∀ᶠ p in F, Between (distTable p) (g tip) (f tip) (g 0) (1/2) := by
    filter_upwards [lf,lg,pin,Unfixed.pseudo law] with p l h e d
    have left := (l {0,tip} (by simp [groups])) tip (by simp) 0 (by simp)
    have right := (h {0,tip} (by simp [rays])) tip (by simp) 0 (by simp)
    rw [zero,one,d.comm] at left
    rw [one] at right
    rw [zero,d.comm (g 0),d.comm (f tip) (g tip),d.comm (f tip)] at e
    constructor <;> linarith only [e,left,right,d.triangle (g tip) (g 0) (f tip)]
  have mg := lg.mono fun _ h =>
    center_between (h {tip,center revealSite,revealSite} (by simp [rays]))
  have first := midpoint law cap st mo mg
  filter_upwards [lf,lg,first,Unfixed.pseudo law] with p l h e d
  have og := (h {0,center revealSite} (by simp [rays])) 0 (by simp) (center revealSite) (by simp)
  have ph := (l {tip,H} (by simp [groups,H])) tip (by simp) H (by simp)
  have hy := (h {revealSite,H} (by simp [rays,H])) H (by simp) revealSite (by simp)
  rw [ha] at ph
  rw [hb,show g H = f H from same.symm] at hy
  change Between (distTable p) (f tip) (g revealSite) (f H) (1/2)
  constructor <;> linarith only [og,ph,hy,e,d.triangle (f tip) (f H) (g revealSite)]
end FiniteReflection
