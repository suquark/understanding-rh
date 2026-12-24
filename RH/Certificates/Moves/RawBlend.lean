-- Modified for the binary proof. See NOTICE.
module
public import RH.Certificates.Moves.RawPair

/-! Add a dummy coordinate so that the source type is inhabited even
when the list of sites is empty. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead.RawMove

variable {K : Subfield ℂ} (w : ℚ ≃+* K) (c : RawCode) (u : Fin c.m → Grid)

theorem linear_sound {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    Recipe (.le (.var (seen w (relocate c (a • c.site + b • u))))
      (.plus (.mul a (.var (seen w c))) (.mul b (.var (seen w (relocate c u)))))) := by
  let x := (Raw.of c.base (c.tensor w)).obj
  let put (s : Fin c.m → Grid) : Option (Fin c.m) → Plane :=
    fun i => i.elim 0 (Survey.site ∘ s)
  let y := Obj.map some x
  have at_site (s : Fin c.m → Grid) :
      seen w (relocate c s) = Obj.map (put s) y := by
    rw [relocate_eq,show y = Obj.map some x from rfl,Obj.map_map]
    rfl
  have origin : seen w c = Obj.map (put c.site) y := at_site c.site
  have middle : seen w (relocate c (a • c.site + b • u)) =
      Obj.map ((a:ℝ) • put c.site + (b:ℝ) • put u) y := by
    rw [relocate_eq,show y = Obj.map some x from rfl,Obj.map_map]
    exact congrArg (fun h => Obj.map h x) (funext fun i => linear_site a b (c.site i) (u i))
  rw [origin,middle,at_site]
  exact Recipe.linear y (put c.site) (put u) ha hb hs

end Certified.RationalRead.RawMove
end
