module
public import RH.Certificates.Moves.RawPairBase

/-! A single finite support table covers both placements and every
rational linear combination of these placements. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead.RawMove
variable {A X : Type} {K : Subfield ℂ} (w : ℚ ≃+* K) [Finite X]

theorem linear_site (a b : ℚ) (x y : Grid) :
    Survey.site (a • x + b • y) = (a:ℝ) • Survey.site x + (b:ℝ) • Survey.site y := by
  rw [site_add,site_scale,site_scale]

theorem pair (x : Obj K A) (f g : A → Plane)
    (h : ∀ i, fixed (f i) ∧ fixed (g i)) :
    ∃ (c : RawCode) (u : Fin c.m → Grid), seen w c = Obj.map f x ∧
      seen w (relocate c u) = Obj.map g x ∧
      ∀ a b : ℚ, seen w (relocate c (a • c.site + b • u)) =
        Obj.map ((a:ℝ) • f + (b:ℝ) • g) x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨c,s,first,apply⟩ := packet w r.lay r.val f (fun i _ => (h i).1)
  let u (i : Fin c.m) := index (g (s i))
  have second (i : Fin c.m) : Survey.site (u i) = g (s i) := (h _).2
  refine ⟨c,u,apply f c.site first,apply g u second,fun a b => apply _ _ ?_⟩
  intro i
  change Survey.site (a • c.site i + b • u i) =
      (a:ℝ) • f (s i) + (b:ℝ) • g (s i)
  rw [linear_site,first,second]

end Certified.RationalRead.RawMove
end
