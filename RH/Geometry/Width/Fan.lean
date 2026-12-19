module
public import RH.Geometry.Width.LocalSlope

@[expose] public noncomputable section
namespace RationalWidth
open Filter Topology
variable {s : Sites} (hs : s.Nonempty)

def baseLine (x : ℝ) := roof hs x - ∑ q ∈ crossings s, (halfJump hs q:ℝ)*|x-q|

lemma remainder_straight (t : ℝ) : Straight (baseLine hs) t := by
  obtain ⟨u⟩ := get_extremes hs t
  let f (q : ℚ) (x : ℝ) := (halfJump hs q:ℝ) * |x-(q:ℝ)|
  by_cases found : ∃ q ∈ crossings s, (q:ℝ) = t
  · obtain ⟨r,hr,et⟩ := found
    have away := Straight.sum ((crossings s).erase r) f (t:=t) (fun q hq =>
      straight_abs _ _ _ (by
        rw [← et]
        exact_mod_cast (Finset.mem_erase.mp hq).1))
    convert u.straight.sub away using 1
    funext x
    rw [baseLine,← Finset.add_sum_erase _ _ hr,u.measured r et,et]
    dsimp only [f]
    ring
  have zero : u.rise = 0 := by_contra fun h => found (u.crossed h)
  have h : Straight (roof hs) t := by simpa [zero] using u.straight
  exact h.sub (Straight.sum _ f (fun q hq => straight_abs _ _ _ (fun eq => found ⟨q,hq,eq⟩)))

lemma zero_intercept : baseLine hs 0 = intercept hs := by
  simp [baseLine,intercept,cast_peak]

def support (x y : ℝ) := s.sup' hs (fun p => (p 0:ℝ)*x + (p 1:ℝ)*y)

lemma as_roof {x : ℝ} (hx : 0 < x) (y : ℝ) :
    support hs x y = x * roof hs (y/x) := by
  have eq (p : Point) : (p 0:ℝ)*x + (p 1:ℝ)*y = x * tilt p (y/x) := by
    unfold tilt
    field_simp
  refine le_antisymm (Finset.sup'_le _ _ fun p hp => ?_) ?_
  · rw [eq]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun q => tilt q (y/x)) hp) hx.le
  obtain ⟨p,hp,h⟩ := Finset.exists_mem_eq_sup' hs (fun p => tilt p (y/x))
  rw [roof,h,← eq]
  exact Finset.le_sup' (fun p => (p 0:ℝ)*x + (p 1:ℝ)*y) hp

def fan (x y : ℝ) := (intercept hs : ℝ) * |x| +
    ∑ q ∈ crossings s, (halfJump hs q:ℝ)*|y-(q:ℝ)*x|

lemma support_formula : ∃ m : ℝ, ∀ x : ℝ, 0 < x → ∀ y, support hs x y = m*y + fan hs x y := by
  obtain ⟨m,h⟩ := straight_all _ (remainder_straight hs)
  refine ⟨m, fun x hx y => ?_⟩
  have l := h (y/x)
  rw [zero_intercept,baseLine,sub_eq_iff_eq_add] at l
  rw [as_roof hs hx,l,mul_add,Finset.mul_sum]
  have eq (q : ℚ) : x * ((halfJump hs q:ℝ)*|y/x - (q:ℝ)|) =
      (halfJump hs q:ℝ)*|y-(q:ℝ)*x| := by
    rw [div_sub' hx.ne', mul_comm x (q:ℝ), abs_div,abs_of_pos hx]
    field_simp
  simp_rw [eq]
  rw [fan,abs_of_pos hx]
  field_simp
  ring

end RationalWidth
