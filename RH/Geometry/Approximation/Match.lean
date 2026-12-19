module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Cvx

/-!
# Finite slope tests

Two coordinate cuts and explicit back-substitution. A cut retains a point
or forms a single binary combination. Apply the same operations to the
original data to propagate any convex constraint.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Motzkin
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
open Classical in
def cut (s : Finset E) (D : E →ₗ[ℝ] ℝ) : Finset E :=
  s.filter (fun x => D x = 0) ∪ Finset.image₂
    (fun x y => (D y / (D y - D x)) • x + (-D x / (D y - D x)) • y)
    (s.filter (fun x => D x < 0)) (s.filter (fun x => 0 < D x))

lemma cut_keep {A : Set E} (hA : Convex ℝ A) {s : Finset E} (h : ∀ x ∈ s, x ∈ A)
    (D : E →ₗ[ℝ] ℝ) : ∀ z ∈ cut s D, z ∈ A ∧ D z = 0 := by
  classical
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
    exact ⟨h _ hz, he⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_image₂.mp hz
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
    have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
    constructor
    · exact hA (h _ hx) (h _ hy) (div_nonneg hy'.le hd.le)
        (div_nonneg (neg_nonneg.mpr hx'.le) hd.le)
        (by rw [← add_div, ← sub_eq_add_neg, div_self hd.ne'])
    · simp only [map_add, map_smul, smul_eq_mul]
      ring

def clamp (lo hi : Finset ℝ) : ℝ :=
  if hl : lo.Nonempty then lo.max' hl else if hh : hi.Nonempty then hi.min' hh else 0

lemma clamp_spec (lo hi : Finset ℝ) (h : ∀ u ∈ lo, ∀ v ∈ hi, u ≤ v) :
    (∀ x ∈ lo, x ≤ clamp lo hi) ∧ (∀ y ∈ hi, clamp lo hi ≤ y) := by
  unfold clamp
  split
  next hl => exact ⟨lo.le_max', h _ (lo.max'_mem _)⟩
  next hl =>
    refine ⟨fun x hx => (hl ⟨x, hx⟩).elim, ?_⟩
    intro y hy
    rw [dite_eq_left (show hi.Nonempty from ⟨_, hy⟩)]
    exact hi.min'_le y hy

def solve (s : Finset E) (D L : E →ₗ[ℝ] ℝ) (r : ℝ) : ℝ :=
  let bound x := (r - L x) / D x
  clamp ((s.filter (fun x => D x < 0)).image bound)
    ((s.filter (fun x => 0 < D x)).image bound)

lemma solve_spec (s : Finset E) (D L : E →ₗ[ℝ] ℝ) (r : ℝ)
    (h : ∀ x ∈ cut s D, L x ≤ r) :
    ∀ x ∈ s, L x + D x * solve s D L r ≤ r := by
  classical
  let lo := s.filter (fun x => D x < 0)
  let hi := s.filter (fun x => 0 < D x)
  let bound (x : E) := (r - L x) / D x
  have hb : ∀ u ∈ lo.image bound, ∀ v ∈ hi.image bound, u ≤ v := by
    intro _ hu _ hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    specialize h _ (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_, hx, _, hy, rfl⟩))
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
    simp only [map_add, map_smul, smul_eq_mul] at h
    field_simp at h
    dsimp only [bound]
    rw [← neg_div_neg_eq (r - L x), div_le_div_iff₀ (neg_pos.mpr hx') hy']
    linarith only [h]
  obtain ⟨hlo, hhi⟩ := clamp_spec _ _ hb
  intro x hx
  rcases lt_trichotomy (D x) 0 with hD | hD | hD
  · have := hlo _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
    exact add_le_of_le_sub_left ((div_le_iff_of_neg' hD).mp this)
  · simpa [hD] using h x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hD⟩))
  · have := hhi _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
    exact add_le_of_le_sub_left ((le_div_iff₀' hD).mp this)

def coord (D : E →ₗ[ℝ] Plane) (i : Fin 2) := (EuclideanSpace.projₗ i).comp D

def zeroes (s : Finset E) (D : E →ₗ[ℝ] Plane) : Finset E :=
  cut (cut s (coord D 0)) (coord D 1)

lemma zeroes_keep {A : Set E} (hA : Convex ℝ A)
    {s : Finset E} (h : ∀ x ∈ s, x ∈ A) (D : E →ₗ[ℝ] Plane) :
    ∀ z ∈ zeroes s D, z ∈ A ∧ D z = 0 := by
  have cv : Convex ℝ {z | z ∈ A ∧ coord D 0 z = 0} :=
    hA.inter ((convex_singleton _).linear_preimage (coord D 0))
  intro z hz
  obtain ⟨⟨ha, h₀⟩, h₁⟩ := cut_keep cv (cut_keep hA h (coord D 0)) (coord D 1) z hz
  refine ⟨ha, ?_⟩
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

def back (s : Finset E) (D : E →ₗ[ℝ] Plane) (L : E →ₗ[ℝ] ℝ) (r : ℝ) : Plane :=
  let b := solve (cut s (coord D 0)) (coord D 1) L r
  !₂[solve s (coord D 0) (L + b • coord D 1) r, b]

lemma back_spec (s : Finset E) (D : E →ₗ[ℝ] Plane) (L : E →ₗ[ℝ] ℝ) (r : ℝ)
    (h : ∀ x ∈ zeroes s D, L x ≤ r) :
    ∀ x ∈ s, L x + ⟪D x, back s D L r⟫ ≤ r := by
  let b := solve (cut s (coord D 0)) (coord D 1) L r
  let a := solve s (coord D 0) (L + b • coord D 1) r
  have hb := solve_spec _ _ _ _ h
  have ha := solve_spec s (coord D 0) (L + b • coord D 1) r fun x hx => by
    simpa [b, mul_comm] using hb x hx
  intro x hx
  specialize ha x hx
  change L x + b * D x 1 + D x 0 * a ≤ r at ha
  change L x + ⟪D x, !₂[a,b]⟫ ≤ r
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  linarith only [ha]

end Motzkin

namespace Pair
open Motzkin

lemma convex_setOf_pl_le (f : PL) : Convex ℝ {p : Pair | p.pl ≤ f} := by
  intro p hp q hq a b ha hb e P
  simp only [pl_apply, add_apply, smul_apply]
  calc
    _ ≤ a * f P + b * f P :=
      add_le_add (mul_le_mul_of_nonneg_left (hp P) ha)
        (mul_le_mul_of_nonneg_left (hq P) hb)
    _ = _ := by rw [← add_mul, e, one_mul]

def difference : Pair × Pair →ₗ[ℝ] Plane :=
  siteLinear.comp (LinearMap.snd ℝ Pair Pair) - siteLinear.comp (LinearMap.fst ℝ Pair Pair)

def crossTable (s t : Finset Pair) := zeroes (s ×ˢ t) difference

lemma cross_spec {s t : Finset Pair} (hs : s.Nonempty) (ht : t.Nonempty) :
    ∀ z ∈ crossTable s t,
    z.1.pl ≤ s.sup' hs Pair.pl ∧ z.2.pl ≤ t.sup' ht Pair.pl ∧ z.1.site = z.2.site := by
  let A := {p : Pair | p.pl ≤ s.sup' hs Pair.pl} ×ˢ {p : Pair | p.pl ≤ t.sup' ht Pair.pl}
  have hA : Convex ℝ A := (convex_setOf_pl_le _).prod (convex_setOf_pl_le _)
  have h : ∀ z ∈ s ×ˢ t, z ∈ A :=
    fun z hz => ⟨Finset.le_sup' Pair.pl (Finset.mem_product.mp hz).1,
      Finset.le_sup' Pair.pl (Finset.mem_product.mp hz).2⟩
  intro z hz
  obtain ⟨hz, he⟩ := zeroes_keep hA h difference z hz
  exact ⟨hz.1, hz.2, (sub_eq_zero.mp he).symm⟩

def rightPoint (s t : Finset Pair) (X : Plane) (r : ℝ) : Plane :=
  back (s ×ˢ t) difference
    ((evalLinear X).comp (LinearMap.fst ℝ Pair Pair) + bLinear.comp (LinearMap.snd ..)) r

lemma split_of_cross (s t : Finset Pair) (X : Plane) (r : ℝ)
    (h : ∀ z ∈ crossTable s t, z.1 X + z.2.b ≤ r)
    (p : Pair) (hp : p ∈ s) (q : Pair) (hq : q ∈ t) :
    p (X - rightPoint s t X r) + q (rightPoint s t X r) ≤ r := by
  let L := (evalLinear X).comp (LinearMap.fst ℝ Pair Pair) + bLinear.comp (LinearMap.snd ..)
  have hQ := back_spec (s ×ˢ t) difference L r h (p,q) (Finset.mem_product.mpr ⟨hp,hq⟩)
  change p X + q.b + ⟪q.site - p.site, rightPoint s t X r⟫ ≤ r at hQ
  simp only [apply_def, inner_sub_left, inner_sub_right] at hQ ⊢
  linarith only [hQ]

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
