import RH.Geometry.Reflection.Pages.Pages
import RH.Tensor.Wires.Basic
import RH.Tensor.Cost.Labels
import RH.Geometry.Reflection.Geometry.CapacityCone
import RH.Geometry.Reflection.Geometry.CapacityVertical
import RH.Geometry.Reflection.Geometry.TriPlaneCut
import RH.Geometry.Reflection.Geometry.OneFlag

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open scoped Classical
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

/-- All readings for a fixed direction from a given grid point.
    The first two are distances. The other three give increments. -/
def arm (S : Finset Plane) (a b c : Plane) : Finset (Finset Plane) :=
  {{a,c},{a,b},{c,a,b},{a,b} ∪ S,insert c ({a,b} ∪ S)}

/-- Include the distance to the centre of the row of sites. -/
def row (S : Finset Plane) (a : Plane) (δ t ε : ℝ) : Finset (Finset Plane) :=
  let b := fun s : ℝ => a + δ • !₂[2*s,0]
  let c := fun s : ℝ => a + δ • !₂[s,ε]
  {{a,!₂[0,a 1]},{tip,a},{a,a+tip},{a+t • tip,a},{a+t • tip,a+tip},{tip,a+tip},{b 1,b (-1)}} ∪
    (arm S a (b 1) (c 1) ∪ arm S a (b (-1)) (c (-1)))

def requests (S : Finset Plane) (r δ t ε : ℝ) (n : ℕ) : Finset (Finset Plane) :=
  (Finset.Icc (-(n:ℤ)) (n:ℤ)).biUnion fun i => row S (basePoint r δ i) δ t ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

namespace FiniteMirror
open SingleFlag

def pairs (A : Finset Plane) :=
  (A ×ˢ A).image (fun z => ({z.1,z.2} : Finset Plane))

/-- The factors to recover and the old width tests on each plane. -/
structure CheckShape where
  old : Finset Plane
  first : Finset (Finset Plane)
  second : Finset (Finset Plane)

namespace CheckShape

def grid (S : Finset Plane) (r δ t ε : ℝ) (n : ℕ) : CheckShape :=
  ⟨S, Capacity.requests S r δ t ε n, ∅⟩

def center (x : Plane) : Plane := (1/2:ℝ) • (tip + x)

def centers (V : Finset Plane) : Finset Plane := (insert reflected V).image center

def groups (V : Finset Plane) : Finset (Finset Plane) :=
  insert {0,tip} (insert {tip,ax (-1/2)} (V.image fun x => {tip,center x,x}))

def rays : Finset (Finset Plane) :=
  {{0,tip},{tip,center revealSite,revealSite},{0,center revealSite},{revealSite,ax (-1/2)}}

def mirror (V : Finset Plane) : CheckShape :=
  ⟨V, insert (centers V) ((groups V).biUnion pairs), rays.biUnion pairs⟩

variable {X : Type} [DecidableEq X]

/-- A site occurs either in the original tensor, as an endpoint, or in a reading. -/
def sites (p : CheckShape) (i j : Plane → X) (o : X) (v : Plane) : Finset X :=
  insert o (((insert tip (insert 0 (insert v (p.old ∪ p.first.biUnion id)))).image i) ∪
    ((insert tip (insert 0 (insert v (p.second.biUnion id)))).image j))

lemma left (p : CheckShape) (i j : Plane → X) (o : X) (v : Plane) (x : Slot p.first) :
    i (place 0 v p.first x) ∈ p.sites i j o v := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  apply Finset.mem_image_of_mem
  rcases x with (b|⟨A,y⟩)
  · cases b <;> simp [place]
  exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A.val,A.property,y.property⟩)

lemma right (p : CheckShape) (i j : Plane → X) (o : X) (v : Plane) (x : Slot p.second) :
    j (place 0 v p.second x) ∈ p.sites i j o v := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  apply Finset.mem_image_of_mem
  rcases x with (b|⟨A,y⟩)
  · cases b <;> simp [place]
  exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
    Finset.mem_biUnion.mpr ⟨A.val,A.property,y.property⟩

lemma source (p : CheckShape) (i j : Plane → X) (o : X) (v : Plane)
    (x : Plane) (h : x ∈ p.old) : i x ∈ p.sites i j o v :=
  Finset.mem_insert_of_mem <| Finset.mem_union_left _ <| Finset.mem_image_of_mem _ <|
    Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <| Finset.mem_union_left _ h

lemma firstTip (p : CheckShape) (i j : Plane → X) (o : X) (v : Plane) :
    i tip ∈ p.sites i j o v :=
  Finset.mem_insert_of_mem <| Finset.mem_union_left _ <| Finset.mem_image_of_mem _ <| Finset.mem_insert_self ..

lemma secondTip (p : CheckShape) (i j : Plane → X) (o : X) (v : Plane) :
    j tip ∈ p.sites i j o v :=
  Finset.mem_insert_of_mem <| Finset.mem_union_right _ <| Finset.mem_image_of_mem _ <| Finset.mem_insert_self ..

end CheckShape
end FiniteMirror
