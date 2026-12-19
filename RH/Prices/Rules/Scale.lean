module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Rules.Soft

import RH.Tensor.Layout.Geometry

public section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open ArcCost
open scoped Classical

lemma width_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    width (s.image (a • ·)) = a * width s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  apply (Cap.planar _).unique
  have e : Cap.support (s.image (a • ·)) = fun g => a * Cap.support s g := by
    funext g
    simp only [Cap.support, dite_eq_left hs, dite_eq_left (hs.image _),
      Finset.sup'_image, Finset.mul₀_sup' ha, Function.comp_def, real_inner_smul_left]
  rw [e]
  exact (Cap.planar s).scale a

end OAI.NumberTheory.Transcendence.Tensor.Flat
