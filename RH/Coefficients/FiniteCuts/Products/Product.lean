module
public import RH.Coefficients.FiniteCuts.Products.Cells

/-! A finite product test at a specified pair of tags. The only
exceptional term has BOTH summands in the box containing the origin. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Bose Set

variable {R L X I J : Type} [CommRing R] [Fintype I] [Fintype J]
    {T : Bose R L X} {p a b : ℕ} {G : ℝ} {x y : Signal R L X}
    {D : I → Set Plane} {E : J → Set Plane}
    {u : I → Signal R L X} {v : J → Signal R L X}
    {A B A₀ B₀ A' B' A₀' B₀' Z : Set Plane}

/-- Every cell meeting A lies in A'. -/
def Encloses (D : I → Set Plane) (A A' : Set Plane) : Prop :=
  ∀ s, ∀ z ∈ D s, ∀ w ∈ D s, w ∈ A → z ∈ A'

/-- Failure of order a+b requires failures of that order on both sides.
Unless both points lie near zero, one of the two lower orders must fail too. -/
def possible (A B A₀ B₀ Z : Set Plane) : Set Plane :=
  {z | ∃ r s : Plane, z = r+s ∧ r ∈ A ∧ s ∈ B ∧
    (r ∈ A₀ ∨ s ∈ B₀ ∨ (r ∈ Z ∧ s ∈ Z))}

theorem Split.product
    (hx : Split T G D x u) (hy : Split T G E y v) (hg : 0 < G)
    (ax : On T p (a+b) G Aᶜ x) (byy : On T p (a+b) G Bᶜ y)
    (ax₀ : On T p a G A₀ᶜ x) (by₀ : On T p b G B₀ᶜ y)
    (ca : Encloses D A A') (cb : Encloses E B B')
    (ca₀ : Encloses D A₀ A₀') (cb₀ : Encloses E B₀ B₀')
    (cx : Encloses D {0} Z) (cy : Encloses E {0} Z) :
    On T p (a+b) G (possible A' B' A₀' B₀' Z)ᶜ (x*y) := by
  classical
  rw [← hx.total, Finset.sum_mul]
  refine On.sum fun i _ => ?_
  rw [← hy.total, Finset.mul_sum]
  refine On.sum fun j _ => ?_
  have lx := hx.loc i
  have ly := hy.loc j
  by_cases meet : ∃ r ∈ D i, ∃ s ∈ E j, r+s ∉ possible A' B' A₀' B₀' Z
  case neg =>
    exact lx.product_outside ly fun r hr s hs hn => meet ⟨r,hr,s,hs,hn⟩
  obtain ⟨r,hr,s,hs,clear⟩ := meet
  by_cases ha : r ∈ A'
  case neg =>
    have fa := hx.miss i ax (fun t ht h => ha (ca i r hr t ht h))
    exact On.const (fa.mul ly.center)
  by_cases hb : s ∈ B'
  case neg =>
    have fb := hy.miss j byy (fun t ht h => hb (cb j s hs t ht h))
    rw [mul_comm]
    exact On.const (fb.mul lx.center)
  have out : ¬ (r ∈ A₀' ∨ s ∈ B₀' ∨ (r ∈ Z ∧ s ∈ Z)) :=
    fun h => clear ⟨r,s,rfl,ha,hb,h⟩
  have ta := hx.miss i ax₀
    (fun t ht h => out (.inl (ca₀ i r hr t ht h)))
  have tb := hy.miss j by₀
    (fun t ht h => out (.inr (.inl (cb₀ j s hs t ht h))))
  apply On.const
  by_cases hc : 0 ∈ D i
  · have hn : 0 ∉ E j := fun h =>
      out (.inr (.inr ⟨cx i r hr 0 hc rfl, cy j s hs 0 h rfl⟩))
    obtain ⟨w,hw,high⟩ := ly.high hn
    rw [mul_comm, Nat.add_comm]
    exact tb.mul_add ta ly.center lx.center hg (ly.off hn) hw high
  · obtain ⟨w,hw,high⟩ := lx.high hc
    exact ta.mul_add tb lx.center ly.center hg (lx.off hc) hw high




end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
