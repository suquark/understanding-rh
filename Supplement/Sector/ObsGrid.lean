import Supplement.Sector.ObsViews

/-! Rational coordinates for the points at the two ends of each cut.
The cast uses the larger absolute coordinate for the normalisation,
including the convention that inversion at zero returns zero. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch OneTarget UniformDigits

namespace TicketInput.RationalView
open Placed BinaryCompute

def vec (x y : ℚ) : Grid := ![x,y]

lemma site_vec (x y : ℚ) : Survey.site (vec x y) = !₂[(x:ℝ),(y:ℝ)] := by
  ext i
  fin_cases i <;> rfl

lemma site_neg (a : Grid) : Survey.site (-a) = -Survey.site a := by
  ext i
  exact Rat.cast_neg (a i)

lemma site_add (a b : Grid) : Survey.site (a+b) = Survey.site a + Survey.site b := by
  ext i
  exact Rat.cast_add (a i) (b i)

lemma site_sub (a b : Grid) : Survey.site (a-b) = Survey.site a - Survey.site b := by
  ext i
  exact Rat.cast_sub (a i) (b i)

lemma site_smul (r : ℚ) (a : Grid) : Survey.site (r • a) = (r:ℝ) • Survey.site a := by
  ext i
  exact Rat.cast_mul r (a i)

lemma site_zero : Survey.site (0 : Grid) = 0 := by
  ext i
  exact Rat.cast_zero

lemma site_axis : Survey.site (vec 1 0) = axis := by
  rw [site_vec,Rat.cast_one,Rat.cast_zero,axis]

open scoped Classical in
lemma real_union (A B : Finset Grid) : realSites (A ∪ B) = realSites A ∪ realSites B :=
  Finset.image_union A B

lemma real_singleton (a : Grid) : realSites {a} = {Survey.site a} := Finset.image_singleton _ _

lemma real_empty : realSites ∅ = ∅ := Finset.image_empty _

open scoped Classical in
lemma real_insert (a : Grid) (s : Finset Grid) :
    realSites (insert a s) = insert (Survey.site a) (realSites s) := Finset.image_insert _ _ _

open scoped Classical in
lemma real_range (m : ℕ) (f : ℕ → Finset Grid) :
    realSites ((Finset.range m).biUnion f) =
      (Finset.range m).biUnion fun i => realSites (f i) := by
  ext p
  simp only [realSites,Finset.mem_image,Finset.mem_biUnion]
  exact ⟨fun ⟨g,⟨j,h,m⟩,e⟩ => ⟨j,h,g,m,e⟩,fun ⟨j,h,g,m,e⟩ => ⟨g,⟨j,h,m⟩,e⟩⟩

def normal (x : ℚ) := vec (-x) 1

lemma site_normal (x : ℚ) : Survey.site (normal x) = BinaryChoice.normal x := by
  rw [normal,site_vec,Rat.cast_neg,Rat.cast_one,BinaryChoice.normal]

def transverse (u : Grid) := vec (-(u 1)) (u 0)

lemma site_transverse (u : Grid) :
    Survey.site (transverse u) = BinaryChoice.transverse (Survey.site u) := by
  rw [transverse,site_vec,Rat.cast_neg]
  rfl

def normalScale (u : Grid) := (max |u 0| |u 1|)⁻¹

lemma scale_eq (u : Grid) : (normalScale u : ℝ) = BinaryChoice.normalScale (Survey.site u) := by
  rw [normalScale,Rat.cast_inv,Rat.cast_max,Rat.cast_abs,Rat.cast_abs]
  rfl

def tips (L Z : ℚ) (u : Grid) : Finset Grid :=
  let w := normalScale u • u
  {-L • w + (2*Z) • transverse w, -L • w - (2*Z) • transverse w}

lemma real_tips (L Z : ℚ) (u : Grid) :
    realSites (tips L Z u) = BinaryChoice.tips L Z (Survey.site u) := by
  simp only [tips, BinaryChoice.tips, real_insert, real_singleton, site_add, site_sub,
    site_smul, site_transverse, scale_eq, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat]

variable (v : Params)

def mark (j : ℕ) : ℚ :=
  if j ≤ nx v.B then
    (j - (nx v.B:ℚ))/(v.B:ℚ)^250 - 1/(v.B:ℚ)^200
  else
    (j - (nx v.B:ℚ) - 1)/(v.B:ℚ)^250 + 1/(v.B:ℚ)^200

lemma mark_eq (j : ℕ) : (mark v j : ℝ) = BinaryChoice.mark v j := by
  unfold mark BinaryChoice.mark
  split <;> push_cast <;> rfl

def direction (j : ℕ) : Grid := normal (mark v j)

lemma site_direction (j : ℕ) :
    Survey.site (direction v j) = BinaryChoice.direction v j := by
  rw [direction,site_normal,mark_eq,BinaryChoice.direction]

def ends := tips (BinaryChoice.rowLength v) (strength v)

lemma ends_eq (u : Grid) : realSites (ends v u) =
    BinaryChoice.tips (BinaryChoice.rowLength v) (BinaryChoice.layout v).layout.Z
      (Survey.site u) := by
  rw [ends,real_tips,Rat.cast_natCast,Rat.cast_natCast,BinaryChoice.strength_cast]

def points (i : Rank v) : Finset Grid :=
  ∅ ∪ (Finset.range i.val).biUnion (fun j => ends v (direction v j)) ∪
    if i.val < bins v.B+1 then ends v (-direction v i.val) else ∅

lemma points_eq (i : Rank v) :
    realSites (points v i) = BinaryChoice.points v ∅ i := by
  unfold points BinaryChoice.points BinaryInitial.path
  split <;> simp only [real_union, real_range, ends_eq, site_neg, site_direction,
    real_empty, BinaryChoice.stop] <;> rfl

end TicketInput.RationalView
