module
public import RH.Prices.Fractions.Diagrams
public import RH.Prices.Planar.FiniteTriangle

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx FiniteRoutes
variable {A : Rows K I} {o z a b : I} {x : Bool → I} {p : Bool → I} {q : I} {t M ε : ℝ}

def sqBound (d : Distance I) (a b o z : I) (t ε : ℝ) :=
  d z o ^ 2 ≤ (1-t) * d z a ^ 2 + t * d z b ^ 2 - t*(1-t)*d a b ^ 2 + ε

/-- The path from a through the common radial point to b has length
at least L. Its weighted sum of squared lengths is at least t(1-t)L². -/
lemma cosineStep {L X Y B r s u : ℝ} (ht : t ∈ Set.Icc 0 1) (hu : 0 < u)
    (nonneg : 0 ≤ L) (path : L ≤ r+s) (short : u*B^2 ≤ ε/2)
    (hr : r^2 ≤ (1-u)*(t*L)^2+u*X^2-u*(1-u)*B^2+u*(ε/2))
    (hs : s^2 ≤ (1-u)*((1-t)*L)^2+u*Y^2-u*(1-u)*B^2+u*(ε/2)) :
    B^2 ≤ (1-t)*X^2+t*Y^2-t*(1-t)*L^2+ε := by
  have pos := sub_nonneg.mpr ht.2
  have low : t*(1-t)*L^2 ≤ (1-t)*r^2+t*s^2 := by
    calc
      _ ≤ t*(1-t)*(r+s)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ nonneg path _) (mul_nonneg ht.1 pos)
      _ ≤ _ := by linarith only [sq_nonneg ((1-t)*r-t*s)]
  apply le_of_mul_le_mul_left _ hu
  linarith only [low,mul_le_mul_of_nonneg_left hr pos,mul_le_mul_of_nonneg_left hs ht.1,
    mul_le_mul_of_nonneg_left short hu.le]

variable [Fintype I]

lemma Diagram.raySq (g : Diagram A o z x)
    (gap : ∀ i, ExactHalf A o (x i) z (p i) q)
    (cap : A.sees fun d => ∀ i j, d i j ≤ M)
    (i : Bool) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (he : 0 < ε) :
    ∀ᶠ d in g.tests, d (src (x i)) (site o z x i (mix u (0,0) (0,1))) ^ 2 ≤
      (1-u)*d (src (x i)) (src o) ^ 2 + u*d (src z) (src (x i)) ^ 2 -
      u*(1-u)*d (src z) (src o) ^ 2 + ε := by
  have k := (g.chart gap cap i).quadratic (a:=(1,0)) (b:=(0,0)) (c:=(0,1))
    (by norm_num [U]) (by norm_num [U]) (by norm_num [U]) hu he
  filter_upwards [k,g.metric] with d h m
  simp only [view,Distance.pull,siteX,siteO,siteZ] at h
  rw [m.comm (src z) (src (x i)),m.comm (src z) (src o)]
  linarith only [(abs_le.mp h).2]


lemma Diagram.square (g : Diagram A o z x)
    (gap : ∀ i, ExactHalf A o (x i) z (p i) q)
    (cap : A.sees fun d => ∀ i j, d i j ≤ M)
    (line : A.sees fun d => Between d (x false) (x true) o t)
    (ht : t ∈ Set.Icc 0 1) (he : 0 < ε) :
    ∀ᶠ d in g.tests, sqBound (d.pull src) (x false) (x true) o z t ε := by
  let u := min 1 ((ε/2)/(M^2+1))
  have up : 0 < u := by unfold u; positivity
  have hu : u ∈ Set.Icc (0:ℝ) 1 := ⟨up.le,min_le_left ..⟩
  have δ := mul_pos up (half_pos he)
  have small : u*(M^2+1) ≤ ε/2 :=
    (le_div_iff₀ (by positivity : 0 < M^2+1)).mp (min_le_right ..)
  filter_upwards [g.metric,g.together gap u hu,g.raySq gap cap false hu δ,
    g.raySq gap cap true hu δ,g.old (Retained.part _ _ _ _) line,
    g.old (Retained.top M) cap] with d m join ha hb h k
  let r := site o z x false (mix u (0,0) (0,1))
  let s := site o z x true (mix u (0,0) (0,1))
  have path : d (src (x false)) (src (x true)) ≤ d (src (x false)) r+d (src (x true)) s := by
    change d r s = 0 at join
    linarith only [m.triangle (src (x false)) r (src (x true)),m.triangle r s (src (x true)),
      join,m.comm s (src (x true))]
  have size : u*d (src z) (src o)^2 ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (Rows.dNonneg m _ _) (k z o) 2).trans
        (le_add_of_nonneg_right zero_le_one)) up.le).trans small
  unfold Between Distance.pull at h
  rw [h.1] at ha
  rw [m.comm _ (src o),h.2] at hb
  exact cosineStep ht up (Rows.dNonneg m _ _) path size ha hb

end InsertRows
