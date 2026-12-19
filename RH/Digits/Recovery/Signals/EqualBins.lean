module
public import RH.Digits.Recovery.Geometry.BinGeometry

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites

/-- Three equal bins give a single tolerance test at their left endpoints. -/
public theorem equal_bins {X Y Z δ r h : ℝ}
    (hδ : 0 < δ) (hgap : X+δ < Y) (h₀ : 0 ≤ r-h) (h₁ : r+h ≤ 1) (hh : 0 ≤ h) :
    (∃ x ∈ Set.Icc X (X+δ), ∃ y ∈ Set.Icc Y (Y+δ), ∃ z ∈ Set.Icc Z (Z+δ),
             |(y-z)/(y-x)-r| ≤ h) ↔
      |(Y-Z)-r*(Y-X)| ≤ δ + h*(Y-X) := by
  have pos : 0 < Y-X := by linarith only [hδ,hgap]
  constructor
  · rintro ⟨x,⟨x₀, x₁⟩, y, ⟨y₀,y₁⟩, z, ⟨z₀,z₁⟩, hit⟩
    let t := (y-z)/(y-x)
    have ht : |t-r| ≤ h := hit
    rw [abs_le] at ht
    have tl : 0 ≤ t := by linarith only [ht.1,h₀]
    have tu : 0 ≤ 1-t := by linarith only [ht.2,h₁]
    have eq : t*(y-x) = y-z := div_mul_cancel₀ _ (by linarith only [x₁,hgap,y₀])
    rw [abs_le]
    constructor
    · linarith only [eq,z₀,mul_le_mul_of_nonneg_left x₁ tl,
        mul_le_mul_of_nonneg_left y₁ tu,mul_le_mul_of_nonneg_right ht.1 pos.le]
    · linarith only [eq,z₁,mul_le_mul_of_nonneg_left x₀ tl,
        mul_le_mul_of_nonneg_left y₀ tu,mul_le_mul_of_nonneg_right ht.2 pos.le]
  · intro hit
    let u := ((Y-Z)-r*(Y-X))/(δ+h*(Y-X))
    have base : 0 < δ+h*(Y-X) := add_pos_of_pos_of_nonneg hδ (mul_nonneg hh pos.le)
    have hu : |u| ≤ 1 := by
      unfold u
      rw [abs_div, abs_of_pos base, div_le_one base]
      exact hit
    have eq : u*(δ+h*(Y-X)) = (Y-Z)-r*(Y-X) := div_mul_cancel₀ _ base.ne'
    let a := δ*(1-u)/2
    let b := δ*(1+u)/2
    have ha : 0 ≤ a ∧ a ≤ δ := by
      unfold a
      rw [abs_le] at hu
      constructor <;> linarith only [mul_le_mul_of_nonneg_left hu.1 hδ.le,
        mul_le_mul_of_nonneg_left hu.2 hδ.le]
    have hb : 0 ≤ b ∧ b ≤ δ := by
      have sum : a+b = δ := by unfold a b; ring
      constructor <;> linarith only [ha.1,ha.2,sum]
    refine ⟨X+a, ⟨by linarith only [ha.1], by linarith only [ha.2]⟩,
      Y+a, ⟨by linarith only [ha.1], by linarith only [ha.2]⟩,
      Z+b, ⟨by linarith only [hb.1], by linarith only [hb.2]⟩, ?_⟩
    have result : (Y+a-(Z+b))/(Y+a-(X+a))-r = h*u := by
      rw [add_sub_add_right_eq_sub, sub_eq_iff_eq_add, div_eq_iff pos.ne']
      unfold a b
      linarith only [eq]
    rw [result,abs_mul,abs_of_nonneg hh]
    exact mul_le_of_le_one_right hh hu

end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
