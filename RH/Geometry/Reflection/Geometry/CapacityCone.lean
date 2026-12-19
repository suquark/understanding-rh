-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Geometry.Reflection.Pages.Pages
import RH.Tensor.Layout.Defs
import RH.Tensor.Wires.MeanWidth
noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence Tensor OAI.LinearAlgebra.SpectralBooks
open scoped Classical RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

lemma width_inc {A : Finset Plane} (hA : A.Nonempty) (v : Plane) :
    Flat.width (insert v A) - Flat.width A =
    ArcCost.amount (fun u => max (⟪u, v⟫ - support A hA u) 0) := by
  symm
  apply ArcCost.Has.value
  have e := (W_eq (Finset.insert_nonempty v A)).sub (W_eq hA)
  simp_rw [support_insert A hA,← max_sub_sub_right,sub_self] at e
  exact e

lemma width_inc_eq {A : Finset Plane} (hA : A.Nonempty) (S : Finset Plane) (v : Plane)
    (h : ∀ u : Plane, support A hA u < ⟪u, v⟫ → ∀ x ∈ S, ⟪u, x⟫ ≤ support A hA u) :
    Flat.width (insert v A) - Flat.width A =
      Flat.width (insert v (A ∪ S)) - Flat.width (A ∪ S) := by
  have hB : (A ∪ S).Nonempty := hA.mono Finset.subset_union_left
  rw [width_inc hA, width_inc hB]
  congr 1
  funext u
  have hle : support A hA u ≤ support _ hB u := by
    exact Finset.sup'_le hA _ fun x hx =>
      (A ∪ S).le_sup' (fun x => ⟪u, x⟫) (Finset.mem_union_left _ hx)
  rcases lt_or_ge (support A hA u) ⟪u, v⟫ with hlt | hge
  · have eq : support A hA u = support _ hB u := by
      apply hle.antisymm
      apply Finset.sup'_le hB
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact A.le_sup' (fun x => ⟪u, x⟫) hx
      · exact h _ hlt _ hx
    rw [eq]
  · rw [max_eq_right (sub_nonpos.mpr hge), max_eq_right (sub_nonpos.mpr (hge.trans hle))]

lemma inner_plane (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma cone {a u : Plane} {δ ε s : ℝ} (hδ : 0 < δ) (hs : |s| = 1)
    (hl : ⟪u, a⟫ < ⟪u, a + δ • !₂[s, ε]⟫)
    (hr : ⟪u, a + δ • !₂[2 * s, (0 : ℝ)]⟫ < ⟪u, a + δ • !₂[s, ε]⟫) :
    |u 0| < ε * u 1 := by
  rw [inner_add_right, real_inner_smul_right, lt_add_iff_pos_right] at hl
  rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    add_lt_add_iff_left, mul_lt_mul_iff_right₀ hδ] at hr
  replace hl := pos_of_mul_pos_right hl hδ.le
  simp [inner_plane] at hl hr
  rw [← mul_one |u 0|, ← hs, ← abs_mul, abs_lt]
  constructor <;> linarith

/-- The same tilt works along the whole horizontal segment at height r.
    Use only the largest horizontal displacement of the controls. -/
lemma strip_tilt {S : Finset Plane} (hS : Controls S) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ a : Plane, |a 0| ≤ r → a 1 = r →
      ∀ u : Plane, |u 0| < ε * u 1 → ∀ x ∈ S, ⟪u, x⟫ ≤ ⟪u, a⟫ := by
  let M := S.sup' ⟨0,hS.origin⟩ (fun x => |x 0|)
  have hm (x : Plane) (hx : x ∈ S) : |x 0| ≤ M := Finset.le_sup' (fun z => |z 0|) hx
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0 hS.origin)
  refine ⟨r / (M+r), by positivity, (div_le_one (by positivity)).mpr (by linarith), ?_⟩
  intro a ha ha' u hu x hx
  have hy : 0 < u 1 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hu) (by positivity)
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hu
  have h : u 0 * (x 0 - a 0) ≤ r * u 1 :=
    calc
      _ ≤ |u 0 * (x 0 - a 0)| := le_abs_self _
      _ ≤ |u 0| * (M + r) := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        linarith only [abs_sub (x 0) (a 0),hm x hx,ha]
      _ ≤ _ := hu.le
  rw [inner_plane,inner_plane,ha']
  linear_combination h + u 1 * hS.lower x hx

/-- Cone increments with a single tilt for every admissible grid point. -/
lemma strip_increment {S : Finset Plane} (hS : Controls S) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ a : Plane, |a 0| ≤ r → a 1 = r →
      ∀ δ : ℝ, 0 < δ → ∀ s : ℝ, |s| = 1 →
      let b := a + δ • !₂[2 * s, 0]
      let c := a + δ • !₂[s, ε]
      Flat.width {c, a, b} - Flat.width {a, b} =
        Flat.width (insert c ({a, b} ∪ S)) - Flat.width ({a, b} ∪ S) := by
  obtain ⟨ε, hε, he, h⟩ := strip_tilt hS hr
  refine ⟨ε, hε, he, ?_⟩
  intro a ha ha' δ hδ s hs b c
  apply width_inc_eq (Finset.insert_nonempty ..)
  intro u hu x hx
  have hl (z : Plane) (hz : z ∈ ({a, b} : Finset Plane)) :
      ⟪u, z⟫ ≤ support {a, b} (Finset.insert_nonempty ..) u :=
    Finset.le_sup' (fun x => ⟪u, x⟫) hz
  have h0 := hl a (by simp)
  exact (h a ha ha' u (cone hδ hs (h0.trans_lt hu) ((hl b (by simp)).trans_lt hu)) x hx).trans h0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
