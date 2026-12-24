module
public import RH.Geometry.Approximation.Pair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The variance estimate uses just two edges of the triangle. A change
of variables reverses the comparison at the same weights. Every signed
integer displacement is a positive combination of two edges up to sign. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Tensor Filter
namespace InsertRows.Uniform.Lattice
variable {Ω : Type*} {G : Filter Ω} {L : Ω → Plane → ℝ}

def Weighted (G : Filter Ω) (L : Ω → Plane → ℝ) : Prop :=
  ∀ x y : Plane, ∀ p q : ℕ, 0 < p → 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ w in G,
    L w ((p:ℝ) • x + (q:ℝ) • y)^2 + (p:ℝ)*q * L w (x-y)^2 ≤
      ((p:ℝ)+q) * (p * L w x^2 + q * L w y^2) + ε

variable (upper : Weighted G L)
  (scale : ∀ x : Plane, ∀ t : ℝ, ∀ᶠ w in G, L w (t • x) = |t| * L w x)

include upper scale in
theorem variance (x y : Plane) (p q : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in G, |L w ((p:ℝ) • x + (q:ℝ) • y)^2 + (p:ℝ)*q * L w (x-y)^2 -
      ((p:ℝ)+q) * (p * L w x^2 + q * L w y^2)| ≤ ε := by
  rcases p.eq_zero_or_pos with rfl|hp
  · filter_upwards [scale y q] with w h
    simp only [Nat.cast_zero,zero_smul,zero_add,zero_mul,h,mul_pow,sq_abs]
    ring_nf
    simpa using he.le
  rcases q.eq_zero_or_pos with rfl|hq
  · filter_upwards [scale x p] with w h
    simp only [Nat.cast_zero,zero_smul,add_zero,mul_zero,zero_mul,h,mul_pow,sq_abs]
    ring_nf
    simpa using he.le
  let z := (p:ℝ) • x + (q:ℝ) • y
  let v := (p:ℝ) • (x-y)
  have back : (p:ℝ) • z + (q:ℝ) • v = ((p:ℝ)*(p+q)) • x := by unfold z v; module
  have diff : z-v = ((p:ℝ)+q) • y := by unfold z v; module
  have pos : 0 < (p:ℝ)*(p+q) := by positivity
  filter_upwards [upper x y p q hp hq ε he,upper z v p q hp hq _ (mul_pos pos he),
    scale x ((p:ℝ)*(p+q)),scale y ((p:ℝ)+q),scale (x-y) p] with w f b hx hy hd
  refine abs_le.mpr ⟨?_,sub_le_iff_le_add'.mpr f⟩
  rw [back,diff,hx,hy] at b
  unfold z v at b
  rw [hd,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs,sq_abs] at b
  apply le_of_mul_le_mul_left _ pos
  linarith only [b]

variable (x y : Plane)
def disp (i j : ℤ) : Plane := (i:ℝ) • x - (j:ℝ) • y
def err (L : Ω → Plane → ℝ) (i j : ℤ) (w : Ω) : ℝ :=
  L w (disp x y i j)^2 - ((i:ℝ)^2*L w x^2 + (j:ℝ)^2*L w y^2 -
    (i:ℝ)*j*(L w x^2 + L w y^2 - L w (x-y)^2))

private lemma coord (i : ℤ) (hi : 0 ≤ i) : (i.toNat:ℝ) = (i:ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hi

include upper scale
private lemma oriented (i j : ℤ) (hi : 0 ≤ i) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in G, |err x y L i j w| ≤ ε := by
  by_cases hj : j ≤ 0
  · filter_upwards [variance upper scale x y i.toNat (-j).toNat ε he] with w h
    rw [coord _ hi,coord _ (neg_nonneg.mpr hj),Int.cast_neg,neg_smul,←sub_eq_add_neg] at h
    unfold err disp
    convert h using 2
    ring
  rcases le_total j i with hji | hij
  · filter_upwards [variance upper scale x (x-y) (i-j).toNat j.toNat ε he] with w h
    rw [coord _ (sub_nonneg.mpr hji),coord _ (le_of_not_ge hj),Int.cast_sub,
        show ((i:ℝ)-j) • x + (j:ℝ) • (x-y) = disp x y i j by unfold disp; module,
        sub_sub_cancel] at h
    unfold err
    convert h using 2
    ring
  · filter_upwards [variance upper scale (x-y) (-y) i.toNat (j-i).toNat ε he,
      scale y (-1)] with w h neg
    simp only [neg_one_smul,abs_neg,abs_one,one_mul] at neg
    rw [coord _ hi,coord _ (sub_nonneg.mpr hij),Int.cast_sub,
        show (i:ℝ) • (x-y) + ((j:ℝ)-i) • (-y) = disp x y i j by unfold disp; module,
        show x-y- -y = x by module,neg] at h
    unfold err
    convert h using 2
    ring

theorem integers (i j : ℤ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in G, |err x y L i j w| ≤ ε := by
  rcases le_total 0 i with hi | hi
  · exact oriented upper scale x y i j hi ε he
  filter_upwards [oriented upper scale x y (-i) (-j) (neg_nonneg.mpr hi) ε he,
    scale (disp x y i j) (-1)] with w h neg
  simp only [neg_one_smul,abs_neg,abs_one,one_mul] at neg
  unfold err at *
  rw [show disp x y (-i) (-j) = -disp x y i j by unfold disp; push_cast; module,
    neg,Int.cast_neg,Int.cast_neg] at h
  convert h using 2
  ring
end InsertRows.Uniform.Lattice
end
