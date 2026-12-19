module
public import RH.Bounds.Pullback.PullGroup

/-! The rows of the grouped table correspond to the independent local
observations in the mathematical definition of the tensor. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open Offset.Columns
variable {X : Type} (d : Data X)

noncomputable def Array.physical (a : Array X) := a.c.layout.map Survey.site

theorem matched_at {V : View Plane X} (h : Shows d.cols V) (s : Plane) (x y : X) :
    (code (grouped d)).physical.rel s ((code (grouped d)).tag x) ((code (grouped d)).tag y) ↔ V.rel s x y := by
  rw [← h]
  constructor
  · intro j c hc e
    have l : (code (grouped d)).like c.grid x y := j c.grid e
    exact (grouped_eq d _ _ _).mp ((code_like _ _ _ _).mp l) _ hc rfl
  · intro j t ht
    exact (code_like _ _ _ _).mpr ((grouped_eq d t x y).mpr
      (fun c hc eq => j c hc ((congrArg ExactSites.point eq).trans ht)))

theorem covers_at [Nonempty X] (s : Plane) (i : Fin (code (grouped d)).c.n) :
    ∃ x, (code (grouped d)).physical.rel s i ((code (grouped d)).tag x) := by
  let a := grouped d
  change ∃ x, ∀ t : Grid, Survey.site t = s → ∀ j, positionList a j = t →
    dye a.labels (read a) j i = dye a.labels (read a) j (position a.labels (read a) x)
  by_cases existsJ : ∃ k, ExactSites.point (positionList a k) = s
  · obtain ⟨k,hk⟩ := existsJ
    obtain ⟨x,hx⟩ := (mem_rows a.labels (read a)).mp
      (List.get_mem (rows a.labels (read a)) i) k
    refine ⟨x,?_⟩
    intro t ht j eq
    have id : j = k := unique_site d
      (ExactSites.injective (((congrArg ExactSites.point eq).trans ht).trans hk.symm))
    subst j
    rw [color]
    exact hx.symm
  · obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x,fun t ht j eq => (existsJ ⟨j,(congrArg ExactSites.point eq).trans ht⟩).elim⟩

theorem represented_at [Nonempty X] {V : View Plane X} (h : Shows d.cols V) :
    ∃ e : Fin (code (grouped d)).c.n ≃ V.Space, (∀ s x y, (code (grouped d)).physical.rel s x y →
      V.layout.rel s (e x) (e y)) ∧ ∀ x, e ((code (grouped d)).tag x) = V.encode x := by
  let L := (code (grouped d)).physical
  let f := (code (grouped d)).tag
  choose l hl using covers_at d
  let u (i : Fin (code (grouped d)).c.n) : V.Space := fun s => V.encode (l s i) s
  have test (s : Plane) (i : Fin (code (grouped d)).c.n) (x : X) :
      u i s = V.encode x s ↔ L.rel s i (f x) := by
    change V.layout.rel s (V.encode _) (V.encode _) ↔ _
    rw [View.rel_layout_encode, ← matched_at d h]
    exact ⟨fun a => (L.equivalence s).trans (hl s i) a,
      fun a => (L.equivalence s).trans ((L.equivalence s).symm (hl s i)) a⟩
  have inj : Function.Injective u := by
    intro i j eq
    apply L.separate
    intro s
    exact (L.equivalence s).trans ((test s i (l s j)).mp (congrFun eq s))
      ((L.equivalence s).symm (hl s j))
  have onto : Function.Surjective u := by
    intro y
    obtain ⟨i,t⟩ := L.glue (f (y 0).out) (fun s => f (y s).out)
    exact ⟨i,funext fun s => ((test s i _).mpr (t s)).trans (Quotient.out_eq (y s))⟩
  refine ⟨Equiv.ofBijective u ⟨inj,onto⟩, ?_, ?_⟩
  · intro s i j q
    exact (test s i (l s j)).mpr ((L.equivalence s).trans q (hl s j))
  · intro x
    exact funext fun s => (test s (f x) x).mpr ((L.equivalence s).refl _)

theorem represented [Nonempty X] {V : View Plane X} (h : Shows d.cols V) :
    ∃ e : Fin (table d).c.n ≃ V.center.Space, (∀ s x y, (table d).physical.rel s x y →
      V.center.layout.rel s (e x) (e y)) ∧ ∀ x, e ((table d).tag x) = V.center.encode x :=
  represented_at d.center (Shows.center (d:=d) h)

end ExactPrice.Pullback
end
