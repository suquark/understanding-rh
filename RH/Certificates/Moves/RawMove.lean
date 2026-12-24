module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Certificates.Moves.RawRestrict
public import RH.Certificates.Tables.CodeGeometry

/-! Coordinates stay rational even when several sites collide. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead.RawMove

def relocate (c : RawCode) (f : Fin c.m → Grid) : RawCode := { c with site := f }
theorem site_add (x y : Grid) :
    Survey.site (x+y) = Survey.site x + Survey.site y := by
  ext i
  exact Rat.cast_add (x i) (y i)

theorem site_scale (q : ℚ) (x : Grid) :
    Survey.site (q • x) = (q:ℝ) • Survey.site x := by
  ext i
  exact Rat.cast_mul q (x i)

variable {K : Subfield ℂ} (w : ℚ ≃+* K) (c d : RawCode)

theorem live_iff : live c.coeff = true ↔ seen w c ≠ 0 := by
  rw [live_obj w,seen,Watch.place,Ne,Ne,Obj.map_eq_zero]

theorem product_eq : seen w (gridProduct c d) = seen w c * seen w d :=
  gridProduct_eq c d w

theorem relocate_eq (f : Fin c.m → Grid) :
    seen w (relocate c f) =
      Obj.map (Survey.site ∘ f) (Raw.of c.base (c.tensor w)).obj :=
  Obj.map_map f Survey.site (Raw.of c.base (c.tensor w)).obj

end Certified.RationalRead.RawMove
end
