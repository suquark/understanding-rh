module
public import RH.Prices.Planar.FiniteGram
public import RH.Geometry.Grid.Accuracy
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open Filter Set
open scoped Classical
noncomputable section

namespace FiniteRoutes

/-- Coordinates of a comparison triangle with vertices (0,0), (a,0), (-q,h).
The horizontal projection can have either sign. The slack g gives a lower
bound on both the base and the height. -/
structure Axes (D : Distance V) (g a q h : ℝ) : Prop where
  ha : g/2 ≤ a
  hh : g/2 ≤ h
  a1 : a ≤ 1
  q1 : |q| ≤ 1
  h1 : h ≤ 1
  a2 : D (0,0) (1,0) = a
  b2 : D (0,0) (0,1)^2 = q^2+h^2
  c2 : D (1,0) (0,1)^2 = (a+q)^2+h^2

private lemma height {a b c g : ℝ} (hg : 0 < g) (hb : b ≤ 1)
    (ab : c+g ≤ a+b) (bc : a+g ≤ b+c) (ca : b+g ≤ a+c) :
    ∃ q h : ℝ, g/2 ≤ a ∧ g/2 ≤ h ∧ |q| ≤ 1 ∧ h ≤ 1 ∧
      b^2 = q^2+h^2 ∧ c^2 = (a+q)^2+h^2 := by
  have ag : g ≤ a := by linarith only [ca,ab]
  have bg : g ≤ b := by linarith only [bc,ab]
  have ap := hg.trans_le ag
  have bp := hg.trans_le bg
  let q := (c^2-a^2-b^2)/(2*a)
  have eq : q*(2*a) = c^2-a^2-b^2 := div_mul_cancel₀ _ (by positivity)
  have fact : (2*a)^2*(b^2-q^2) = (a+b-c)*(a+c-b)*((a+b+c)*(b+c-a)) := by
    calc
      _ = (2*a)^2*b^2-(q*(2*a))^2 := by ring
      _ = _ := by rw [eq]; ring
  have left : a*g ≤ (a+b-c)*(a+c-b) := by
    have k := mul_nonneg (show 0 ≤ a+b-c-g by linarith only [ab])
      (show 0 ≤ a+c-b-g by linarith only [ca])
    linarith only [k,mul_le_mul_of_nonneg_right ag hg.le]
  have right : a*g ≤ (a+b+c)*(b+c-a) :=
    mul_le_mul (by linarith only [hg,bc,ap]) (by linarith only [bc]) hg.le
      (by linarith only [hg,bc,ap])
  have sq : (g/2)^2 ≤ b^2-q^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 2*a by positivity))
    have pos := mul_nonneg ap.le hg.le
    linarith only [fact,mul_le_mul left right pos (pos.trans left)]
  let h := Real.sqrt (b^2-q^2)
  have hs : h^2 = b^2-q^2 := Real.sq_sqrt ((sq_nonneg _).trans sq)
  have hp : 0 ≤ h := Real.sqrt_nonneg _
  refine ⟨q,h,by linarith only [ag,hg],?_,?_,?_,?_,?_⟩
  · apply (sq_le_sq₀ (by positivity) hp).mp
    rwa [hs]
  · refine le_trans ((sq_le_sq₀ (abs_nonneg q) bp.le).mp ?_) hb
    rw [sq_abs]
    linarith only [hs,sq_nonneg h]
  · refine le_trans ((sq_le_sq₀ hp bp.le).mp ?_) hb
    linarith only [hs,sq_nonneg q]
  · linarith only [hs]
  · linarith only [hs,eq]

lemma axes {D : Distance V} {g : ℝ} (_ps : IsPseudo D) (hg : 0 < g)
    (wide : Wide D g) : ∃ a q h : ℝ, Axes D g a q h := by
  obtain ⟨ha,hb,_,ab,bc,ca⟩ := wide
  obtain ⟨q,h,ag,hh,q1,h1,b2,c2⟩ := height hg hb ab bc ca
  exact ⟨_,q,h,ag,hh,ha,q1,h1,rfl,b2,c2⟩

def embed (a q h : ℝ) (x : V) : Plane := GridApprox.xy (a*x.1 - q*x.2) (h*x.2)

namespace Axes
variable {D : Distance V} {g a q h : ℝ}
  (ax : Axes D g a q h)

include ax
lemma model (x y : V) :
    dist (embed a q h x) (embed a q h y)^2 = gram D x y := by
  rw [GridApprox.pair_sq]
  change ((a*x.1-q*x.2)-(a*y.1-q*y.2))^2+(h*x.2-h*y.2)^2 = _
  dsimp only [gram]
  rw [ax.a2,ax.b2,ax.c2]
  ring

lemma inverse (hg : 0 < g) :
    |1/a| ≤ 4/g^2 ∧ |q/(a*h)| ≤ 4/g^2 ∧ |1/h| ≤ 4/g^2 := by
  have gp : 0 < g/2 := by positivity
  have bound {x : ℝ} (hx : g/2 ≤ x) : |1/x| ≤ 4/g^2 := by
    rw [abs_of_pos (one_div_pos.mpr (gp.trans_le hx)),div_le_div_iff₀ (gp.trans_le hx)
        (sq_pos_of_pos hg)]
    linarith only [mul_le_mul_of_nonneg_left (ax.ha.trans ax.a1) hg.le,hx]
  refine ⟨bound ax.ha,?_,bound ax.hh⟩
  have ap := gp.trans_le ax.ha
  have hp := gp.trans_le ax.hh
  rw [abs_div,abs_of_pos (mul_pos ap hp),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ax.q1 (sq_nonneg g),
    mul_le_mul ax.ha ax.hh gp.le ap.le]
end Axes
end FiniteRoutes
