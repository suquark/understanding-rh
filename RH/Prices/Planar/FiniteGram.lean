module
public import RH.Prices.Planar.FiniteTriangle

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open Filter Set
open scoped Classical
noncomputable section

namespace FiniteRoutes

def Wide (D : Distance V) (g : ℝ) : Prop :=
  let a := D (0,0) (1,0)
  let b := D (0,0) (0,1)
  let c := D (1,0) (0,1)
  a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ c+g ≤ a+b ∧ a+g ≤ b+c ∧ b+g ≤ a+c

/-- The quadratic form determined by the three squared side lengths. -/
def gram (D : Distance V) (x y : V) : ℝ :=
  let a := D (0,0) (1,0)
  let b := D (0,0) (0,1)
  let c := D (1,0) (0,1)
  (x.1-y.1)^2 * a^2 + (x.2-y.2)^2 * b^2 +
    (x.1-y.1)*(x.2-y.2)*(a^2+b^2-c^2)

lemma gram_symm (D : Distance V) (x y : V) : gram D x y = gram D y x := by
  unfold gram; ring

lemma gram_mix (D : Distance V) (a b c : V) (t : ℝ) :
    gram D a (mix t b c) = (1-t)*gram D a b+t*gram D a c-t*(1-t)*gram D b c := by
  simp only [gram,mix,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

namespace Chart
variable {Ω : Type*} {F : Filter Ω} {d : Ω → Distance V} {M : ℝ}
  (chart : Chart F d M) {a b x y z : V} {ε : ℝ}

private lemma slope {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ t ∈ Icc (0:ℝ) 1, (u+v)*(1-t) = u ∧ (u+v)*t = v := by
  rcases (add_nonneg hu hv).eq_or_lt with zero|pos
  · exact ⟨0, left_mem_Icc.mpr zero_le_one, by linarith, by linarith⟩
  have eq := mul_div_cancel₀ v pos.ne'
  exact ⟨v/(u+v), ⟨div_nonneg hv pos.le,(div_le_one pos).mpr (le_add_of_nonneg_left hu)⟩,
    by linarith only [eq], eq⟩

include chart

/-- One scaled segment from a vertex to the opposite side.
No division by a measured distance occurs, even in a collapsed triangle. -/
private lemma ray (ha : a ∈ U) (hb : b ∈ U) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (cap : u+v ≤ 1)
    (eq : b-a = u • (y-x) + v • (z-x))
    (sides : ∀ D : Distance V, IsPseudo D → D x y^2 = gram D x y ∧
      D x z^2 = gram D x z ∧ D y z^2 = gram D y z)
    (he : 0 < ε) : ∀ᶠ s in F, |d s a b^2 - gram (d s) a b| ≤ ε := by
  obtain ⟨t,ht,left,right⟩ := slope hu hv
  have vec : b-a = (u+v) • (mix t y z - x) := by
    rw [eq]
    have e : mix t y z - x = (1-t) • (y-x) + t • (z-x) := by unfold mix; module
    rw [e,smul_add,← mul_smul,← mul_smul,left,right]
  have pos := add_nonneg hu hv
  have fac : (u+v)^2 ≤ 1 := by simpa using pow_le_pow_left₀ pos cap 2
  filter_upwards [chart.pseudo,chart.scaled ha hb hx (inside hy hz ht) ⟨pos,cap⟩ vec,
    chart.quadratic hx hy hz ht he] with p ps scale norm
  obtain ⟨xy,xz,yz⟩ := sides (d p) ps
  rw [xy,xz,yz,← gram_mix] at norm
  have model : gram (d p) a b = (u+v)^2 * gram (d p) x (mix t y z) := by
    have fst := congrArg Prod.fst vec
    have snd := congrArg Prod.snd vec
    rw [gram_symm _ a b,gram_symm _ x,gram,gram]
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at fst snd
    rw [fst,snd]
    ring
  rw [scale,mul_pow,model,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) fac).trans norm

private lemma flip (h : ∀ᶠ s in F, |d s b a^2 - gram (d s) b a| ≤ ε) :
    ∀ᶠ s in F, |d s a b^2 - gram (d s) a b| ≤ ε := by
  filter_upwards [chart.pseudo,h] with s ps k
  rwa [gram_symm,ps.comm]

/-- Up to reversal, the three barycentric differences have only one
negative entry. Its absolute value scales the one required segment. -/
theorem gram_bound (ha : a ∈ U) (hb : b ∈ U) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in F, |d s a b^2 - gram (d s) a b| ≤ ε := by
  have o : (0,0) ∈ U := by norm_num [U]
  have i : (1,0) ∈ U := by norm_num [U]
  have j : (0,1) ∈ U := by norm_num [U]
  suffices ordered : ∀ {a b : V}, a ∈ U → b ∈ U → a.1 ≤ b.1 →
      ∀ᶠ s in F, |d s a b^2 - gram (d s) a b| ≤ ε by
    rcases le_total a.1 b.1 with left|right
    · exact ordered ha hb left
    · exact chart.flip (ordered hb ha right)
  intro a b h k hx
  rcases le_total a.2 b.2 with hy|hy
  · refine chart.ray h k o i j (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
      (by linarith only [h.1,h.2.1,k.2.2]) ?_ ?_ he
    · ext <;> simp
    · intro D _
      norm_num [gram]
  rcases le_total (a.1+a.2) (b.1+b.2) with more|less
  · apply chart.flip
    refine chart.ray k h i o j (sub_nonneg.mpr more) (sub_nonneg.mpr hy)
      (by linarith only [k.2.2,k.2.1,h.1]) ?_ ?_ he
    · ext <;> simp
      ring
    · intro D m
      rw [m.comm (1,0) (0,0)]
      norm_num [gram]
  · refine chart.ray h k j o i (sub_nonneg.mpr less) (sub_nonneg.mpr hx)
      (by linarith only [h.2.2,h.1,k.2.1]) ?_ ?_ he
    · ext <;> simp
      ring
    · intro D m
      rw [m.comm (0,1) (0,0),m.comm (0,1) (1,0)]
      norm_num [gram]

end Chart
end FiniteRoutes
