-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Wires.FireGrid
import all RH.Coefficients.Sectors.Placement
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {L X I : Type} [Finite L] [Finite X] [Finite I]
  (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (hnv : IsNonarchimedean v₀)
include hnv

theorem hot_site (a : Graded K L X I) (n : ℕ) (d : Deg X I)
    (r₁ r₂ : X → Plane) (q₁ q₂ : I → Plane)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) {δ : ℝ} (hd : 0 < δ) :
    let f (r : X → Plane) (q : I → Plane) (u : Ω) :=
      P.see (({ a with row := r, tap := q }).sectorView n d) (a.sector n d) u
    ∀ᶠ u in G, f (s • r₁ + t • r₂) (s • q₁ + t • q₂) u ≤
      s * f r₁ q₁ u + t * f r₂ q₂ u + δ := by
  let V := placed (a.label.center.map (fun z => (z, z))) (fun x => (r₁ x, r₂ x))
    (fun i => (q₁ i, q₂ i)) n d
  have A : V.map Prod.fst = ({ a with row := r₁, tap := q₁ }).sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have B : V.map Prod.snd = ({ a with row := r₂, tap := q₂ }).sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have C : V.map (s • Prod.fst + t • Prod.snd) =
      ({ a with row := s • r₁ + t • r₂, tap := s • q₁ + t • q₂ }).sectorView n d := by
    refine placed_map _ _ _ _ _ _ _ ?_ (fun _ => rfl) (fun _ => rfl)
    rw [View.map_map]
    simp only [Function.comp_def, Pi.add_apply, Pi.smul_apply, ← add_smul, hst, one_smul]
    exact View.map_id _
  have h := P.see_mix hnv V Prod.fst Prod.snd (a.sector n d) hs ht hst hd
  rw [A,B,C] at h
  exact h

theorem hot_shift [Subsingleton L] (a : Graded K L X I) (n : ℕ) (d : Deg X I)
    (z : Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in G, |P.see (({a with row := fun i => a.row i + z, tap := fun i => a.tap i + z}).sectorView n d) (a.sector n d) u -
        P.see (a.sectorView n d) (a.sector n d) u| ≤ δ := by
  rw [← placed_map a.label.center a.row a.tap _ _ _ (· + z)]
  · exact P.see_shift hnv _ _ _ hd
  · ext s x y
    rw [Subsingleton.elim x y]
    exact iff_of_true (View.refl ..) (View.refl ..)
  · exact fun _ => rfl
  · exact fun _ => rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

attribute [local implicit_reducible] place addTap addTaps

variable [Finite L] [Finite X] (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (t : ℝ)
  (T : Bose R L X) (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)

include hnv
theorem fire_mix {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1) :
    let A := (T.place r₁ a₁).grid j₀ t
    let B := (T.place r₂ a₂).grid j₀ t
    let C := (T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).grid j₀ t
    ∀ (r : C.LiveTest) (ε : ℝ), 0 < ε →
      ∃ (a : A.LiveTest) (b : B.LiveTest), ∀ᶠ p in G, P.grade C r p ≤
        u * P.grade A a p + v * P.grade B b p + ε := by
  intro A B C
  rintro ⟨⟨n,d⟩,hn,live⟩ ε he
  change 0 < n at hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have geom := hot_site P hnv C n d A.row B.row A.tap B.tap hu hv hs (mul_pos he hp)
  have comb {A : Type} (e : A →₀ ℕ) (b c : A → Pair) :
      e.sum (fun i n => (n : ℝ) * ((u • b + v • c) i).b) =
        u * e.sum (fun i n => (n : ℝ) * (b i).b) +
        v * e.sum (fun i n => (n : ℝ) * (c i).b) := by
    rw [Finsupp.mul_sum, Finsupp.mul_sum, ← Finsupp.sum_add]
    congr 1
    funext i n
    simp only [Pi.add_apply, Pi.smul_apply, Pair.add_b, Pair.smul_b, smul_eq_mul]
    ring
  have sc : C.score d = u * A.score d + v * B.score d := by
    simp only [A, B, C, grid, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, place, comb]
    ring

  refine ⟨⟨⟨n,d⟩,hn,live⟩,⟨⟨n,d⟩,hn,live⟩,?_⟩
  filter_upwards [geom] with p g
  have h : P.see (C.sectorView n d) (C.sector n d) p ≤
      u * P.see (A.sectorView n d) (A.sector n d) p +
      v * P.see (B.sectorView n d) (B.sector n d) p + ε*n := g
  simp only [PriceDescent.Window.Family.grade,sc,← mul_div_assoc,← add_div]
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [h]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
