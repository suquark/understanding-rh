module
public import RH.Coefficients.Payments.SectorIntegral
public import RH.Bounds.PrimePowers.Balance.SectorBill

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel Setting PriceDescent.Window Graded
attribute [local implicit_reducible] Bose.map

variable {Ω : Type*} {G : Filter Ω} {L : Type} [Fintype L]

omit [Fintype L] in
private lemma plain_change {R B X : Type} [CommRing R] [CommRing B] [Finite X]
    (j : R →+* B) (T : Bose R L X) (t : ℝ) (n : ℕ) (d : Deg X T.I) :
    ((T.map j).graded t 1).sector n d = j ∘ (T.graded t 1).sector n d := by
  refine funext fun x => Graded.sector_map (T.graded t 1) ((T.map j).graded t 1) j ?_ x
  intro l e
  simpa only [map_one] using T.graded_map_coeff t j 1 l e

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
    {v : FinPlace ℚ} (v0 : FinPlace K)
    {B : Type} [Field B] (j : K →+* B)
    (D : LocalData v.whole B v.resPrime.val) {H : AbsoluteValue B ℝ}
    (r : Family G H (id : Plane → Plane)) (hw : IsNonarchimedean H)
    (row : Ω → Unified.Row K) (proj : Filter.map row G = plus Z) (t : ℝ)

theorem returns_family (eq : j.comp (i.comp v.whole.subtype) = D.φ)
    (hint : ∀ x : v.whole, v0.abv (i x.val) ≤ 1)
    (limit : ∀ {X : Type} [Finite X] (M : Layout Plane X) (T : X → K), T ≠ 0 →
      (∀ x, v0.abv (T x) ≤ 1) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ u in G, r.real M (j ∘ T) u ≤ (row u).H (ticket M T) + δ) :
    Returns Z i (r.readout D.φ t hw (L := L)).plain row proj t := by
  intro X _ T
  let f := i.comp v.whole.subtype
  let A := (T.map f).graded t 1
  let C := (T.map D.φ).graded t 1
  change Costs G (r.grade C) (fun a u => A.reading a (row u)) 0
  rintro ⟨⟨n,d⟩,hn,hc⟩ ε he
  let V := A.sectorView n d
  have e : C.sector n d = j ∘ A.sector n d := by
    unfold C A
    rw [plain_change,plain_change,← eq]
    rfl
  have ha : A.sector n d ≠ 0 := fun h => hc (by rw [e,h];ext; simp)
  have nz : V.expand (A.sector n d) ≠ 0 :=
    (not_congr ((A.sectorView_separates _ _).expand_eq_zero _)).mpr ha
  have hi : ∀ x, v0.abv (V.expand (A.sector n d) x) ≤ 1 := by
    rw [show A.sector n d = f ∘ (T.graded t 1).sector n d from plain_change f T t n d,
      V.expand_hom f]
    exact fun _ => hint _
  let z : A.LiveTest := ⟨⟨n,d⟩,hn,ha⟩
  refine ⟨{z},?_⟩
  filter_upwards [limit V.layout _ nz hi (ε*n) (by positivity)] with u hu
  refine ⟨z,Finset.mem_singleton_self _,?_⟩
  change (r.real V.layout (V.expand (C.sector n d)) u + A.score d) / n ≤
    ((row u).H (ticket V.layout (V.expand (A.sector n d))) + A.score d) / n + 0 + ε
  rw [e,V.expand_hom,add_zero,div_le_iff₀ (by exact_mod_cast hn),add_mul,
    div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
  linarith only [hu]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
