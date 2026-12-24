module
public import Supplement.Copy.Sufficient
public import Supplement.Copy.Witness

/-! Visibility, stable zero increment and the distinguishing-site hull agree for finite additive data. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open UniformDigits.Line Finset Filter Real
open scoped Classical RealInnerProductSpace
namespace LineCriterion

variable {I E A G : Type} [Fintype I] [Finite E] [Finite A] [Finite G]
    [AddCommGroup E] [AddCommGroup A] [AddCommGroup G]
    {f : I → E →+ A} {z : E →+ G} {p : I → Plane} {d : Plane}
variable {Ω : Type*} {μ : Filter Ω} {k : Type} [Field k] (J : Ice μ k)

theorem iff_test [μ.NeBot] :
    Known J (table p f) d (z : E → G) ↔ Test p d f z := by
  refine ⟨?_,free_of_test J⟩
  intro free g pos
  by_contra bad
  obtain ⟨W,ε,hw,he,forces⟩ := witness J pos bad
  obtain ⟨b,lt⟩ := exists_nat_one_div_lt he
  obtain ⟨_,ge,le⟩ := (forces.and (free W hw (b+1) (Nat.succ_pos b))).exists
  rw [Nat.cast_add,Nat.cast_one] at le
  linarith only [ge,le,lt]

def changed (p : I → Plane) (f : I → E →+ A) (e : E) :=
  (univ.filter fun i => f i e ≠ 0).image p

omit [Finite E] [Finite A] [Finite G] in
lemma test_hull : Test p d f z ↔
    ∀ e : E, z e ≠ 0 → d ∈ Cell.hull (changed p f e) := by
  constructor
  · intro h e ne
    apply (Cell.mem_iff ..).mpr
    intro g
    by_contra! b
    have pos := ((Cell.hull (changed p f e)).support_nonneg_apply g).trans_lt b
    refine ne (h g pos e fun i hi => ?_)
    by_contra n
    have hit : p i ∈ changed p f e := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,n⟩)
    exact b.not_ge ((mem_filter.mp hi).2.trans ((Cell.hull _).inner_le_support
      (Cell.mem_hull hit) g))
  · intro h g hg e obs
    by_contra ne
    have le := (Cell.hull (changed p f e)).inner_le_support (h e ne) g
    have small : ∀ x ∈ insert (0:Plane) (changed p f e), ⟪x,g⟫ < ⟪d,g⟫ := by
      intro x hx
      rcases mem_insert.mp hx with h|h
      · simpa [h]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact lt_of_not_ge fun l => (mem_filter.mp hi).2 (obs i (mem_filter.mpr ⟨mem_univ i,l⟩))
    obtain ⟨x,hx,best⟩ := exists_max_image _ (fun x : Plane => ⟪x,g⟫)
      (insert_nonempty (0:Plane) (changed p f e))
    exact (small x hx).not_ge <| le.trans <| (Cell.support_hull_le ..).mpr
      ⟨by simpa using best 0 (mem_insert_self ..), fun y hy => best y (mem_insert_of_mem hy)⟩

theorem iff_hull [μ.NeBot] :
    Known J (table p f) d (z : E → G) ↔
    ∀ e : E, z e ≠ 0 → d ∈ Cell.hull (changed p f e) :=
  (iff_test J).trans test_hull

end LineCriterion
end
