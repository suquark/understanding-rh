module
public import RH.Geometry.Width.RationalRoof

/-! Near t the upper envelope is given by the least and greatest slopes
among the active lines. The difference between them is rational. -/
@[expose] public noncomputable section
namespace RationalWidth
open Filter Topology
variable {s : Sites} {hs : s.Nonempty} {t : ℝ}

structure Extremes (hs : s.Nonempty) (t : ℝ) where
  lo : Point
  hi : Point
  low : lo ∈ onTop hs t
  high : hi ∈ onTop hs t
  least : ∀ p ∈ onTop hs t, lo 1 ≤ p 1
  greatest : ∀ p ∈ onTop hs t, p 1 ≤ hi 1

lemma get_extremes (hs : s.Nonempty) (t : ℝ) : Nonempty (Extremes hs t) := by
  obtain ⟨a,ha,la⟩ := Finset.exists_min_image _ (fun p : Point => p 1) (onTop_nonempty hs t)
  obtain ⟨b,hb,lb⟩ := Finset.exists_max_image _ (fun p : Point => p 1) (onTop_nonempty hs t)
  exact ⟨⟨a,b,ha,hb,la,lb⟩⟩

lemma member {p : Point} (h : p ∈ onTop hs t) : p ∈ s ∧ tilt p t = roof hs t :=
  Finset.mem_filter.mp h

namespace Extremes
variable (u : Extremes hs t)

def rise : ℚ := (u.hi 1 - u.lo 1) / 2

lemma measured (q : ℚ) (eq : (q:ℝ) = t) : halfJump hs q = u.rise := by
  have e : onTop hs t = active hs q := by rw [←eq,onTop_rat]
  have low : (active hs q).inf' (active_exists hs q) (fun p => p 1) = u.lo 1 := by
    refine le_antisymm (Finset.inf'_le _ (e ▸ u.low : u.lo ∈ active hs q)) ?_
    exact Finset.le_inf' _ _ (fun p hp => u.least p (e.symm ▸ hp))
  have high : (active hs q).sup' (active_exists hs q) (fun p => p 1) = u.hi 1 := by
    refine le_antisymm ?_ (Finset.le_sup' (fun p => p 1) (e ▸ u.high : u.hi ∈ active hs q))
    exact Finset.sup'_le _ _ (fun p hp => u.greatest p (e.symm ▸ hp))
  rw [halfJump,low,high,rise]

lemma crossed (diff : u.rise ≠ 0) : ∃ q ∈ crossings s, (q:ℝ) = t := by
  obtain ⟨ha,a⟩ := member u.low
  obtain ⟨hb,b⟩ := member u.high
  refine ⟨_,Finset.mem_image.mpr ⟨(u.lo,u.hi),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
  have nz : ((u.hi 1:ℝ) - u.lo 1) ≠ 0 := by
    have nz' : u.hi 1 - u.lo 1 ≠ 0 := left_ne_zero_of_mul (by
      rw [← div_eq_mul_inv]; exact diff : (u.hi 1 - u.lo 1) * (2:ℚ)⁻¹ ≠ 0)
    exact_mod_cast nz'
  dsimp only
  push_cast
  rw [div_eq_iff nz]
  unfold tilt at a b
  linarith only [a,b]

lemma local_roof :
    ∀ᶠ x in 𝓝 t, roof hs x = if x ≤ t then tilt u.lo x else tilt u.hi x := by
  have small : ∀ᶠ x in 𝓝 t, ∀ p ∈ s, tilt p x ≤
      if x ≤ t then tilt u.lo x else tilt u.hi x := by
    rw [Finset.eventually_all]
    intro p hp
    rcases (Finset.le_sup' (fun p => tilt p t) hp).lt_or_eq with h|h
    · have sep (q : Point) (hq : q ∈ onTop hs t) :
          ∀ᶠ x in 𝓝 t, tilt p x < tilt q x := by
        have eq : tilt p t < tilt q t := h.trans_eq (member hq).2.symm
        exact (show ContinuousAt (fun x => tilt p x) t by unfold tilt; fun_prop).eventually_lt
          (show ContinuousAt (fun x => tilt q x) t by unfold tilt; fun_prop) eq
      filter_upwards [sep u.lo u.low,sep u.hi u.high] with x a b
      split <;> first | exact a.le | exact b.le
    have top : p ∈ onTop hs t := Finset.mem_filter.mpr ⟨hp,h⟩
    have low : (u.lo 1:ℝ) ≤ p 1 := by exact_mod_cast u.least p top
    have high : (p 1:ℝ) ≤ u.hi 1 := by exact_mod_cast u.greatest p top
    have lo := (member u.low).2
    have hi := (member u.high).2
    change tilt p t = roof hs t at h
    refine .of_forall fun x => ?_
    unfold tilt at lo hi h ⊢
    split
    · next le => linarith only [lo,h,mul_le_mul_of_nonpos_right low (sub_nonpos.mpr le)]
    · next lt => linarith only [hi,h,mul_le_mul_of_nonneg_right high (sub_nonneg.mpr (le_of_not_ge lt))]
  filter_upwards [small] with x h
  refine le_antisymm (Finset.sup'_le _ _ h) ?_
  split
  · exact Finset.le_sup' (fun p => tilt p x) (member u.low).1
  exact Finset.le_sup' (fun p => tilt p x) (member u.high).1

lemma straight : Straight (fun x => roof hs x - (u.rise:ℝ)*|x-t|) t := by
  let m := ((u.lo 1:ℝ) + u.hi 1)/2
  refine ⟨m,roof hs t - m*t,?_⟩
  filter_upwards [u.local_roof] with x hx
  rw [hx]
  have a := (member u.low).2
  have b := (member u.high).2
  dsimp [m,rise]
  push_cast
  unfold tilt at a b ⊢
  split
  · next h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith only [a]
  · next h => rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]; linarith only [b]

end Extremes
end RationalWidth
