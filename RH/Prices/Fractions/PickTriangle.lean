module
public import RH.Prices.Interpolate.ThreeRays
public import RH.Prices.Fractions.Diagrams
public import RH.Prices.Planar.FiniteSeed

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx FiniteRoutes
variable {A : Rows K I} {o z a b : I} {x : Bool → I} {p : Bool → I} {q : I} {t M ε : ℝ}

def bothGaps (d : Distance I) (a b o z : I) (r : ℝ) :=
  r ≤ excess d o a z ∧ r ≤ excess d o b z

lemma keepGaps (K : Type) [Field K] (a b o z : I) (r : ℝ) :
    Retained K (fun d => bothGaps d a b o z r) :=
  Retained.both (Retained.le (fun _ => r) (fun d => d o a + d o z - d a z)
      (hb:=.sub (.add (.edge o a) (.edge o z)) (.edge a z)))
    (Retained.le (fun _ => r) (fun d => d o b + d o z - d b z)
      (hb:=.sub (.add (.edge o b) (.edge o z)) (.edge b z)))

lemma bothGaps.step {d e : Distance I} {r : ℝ} (h : bothGaps d a b o z r)
    (c : Contracts d e o) : bothGaps e a b o z r := by
  unfold bothGaps excess at *
  rw [c.radii,c.radii,c.radii]
  exact ⟨h.1.trans (sub_le_sub_left (c.down a z) _),h.2.trans (sub_le_sub_left (c.down b z) _)⟩

/-- On a tie use the first endpoint. This choice is fixed before any
contractions and before the coordinates of the triangle are requested. -/
def longer (a b : I) (t : ℝ) := if 1-t ≤ t then a else b

private lemma margins {u v b c e g : ℝ} (large : v ≤ u) (small : 0 < v)
    (hg : 0 < g) (left : g ≤ u+b-c) (right : g ≤ v+b-e)
    (path : u+v ≤ c+e) (joint : (u+v)*b ≤ u*e+v*c) :
    c+g ≤ u+b ∧ u+g ≤ b+c ∧ b+g ≤ u+c := by
  refine ⟨by linarith only [left],by linarith only [path,right],?_⟩
  apply le_of_mul_le_mul_left _ small
  linarith only [joint,mul_le_mul_of_nonneg_left right (small.le.trans large),
    mul_le_mul_of_nonneg_right large hg.le]

lemma longMargins {d : Distance I} {r : ℝ} (m : IsPseudo d) (line : Between d a b o t)
    (gap : bothGaps d a b o z r) (joint : d o z ≤ (1-t)*d a z+t*d b z)
    (hr : 0 < r) :
    d (longer a b t) z + r ≤ d o (longer a b t) + d o z ∧
    d o (longer a b t) + r ≤ d o z + d (longer a b t) z ∧
    d o z + r ≤ d o (longer a b t) + d (longer a b t) z := by
  have len : d o a + d o b = d a b := by rw [m.comm o a,line.1,line.2]; ring
  have path := m.triangle a z b
  rw [m.comm z b,← len] at path
  have mix : (d o a+d o b)*d o z ≤ d o a*d b z + d o b*d a z := by
    rw [len,m.comm o a,line.1,line.2]
    linarith only [mul_le_mul_of_nonneg_left joint (Rows.dNonneg m a b)]
  unfold longer
  split
  · next h =>
      have k : d o b ≤ d o a := by
        rw [m.comm o a,line.1,line.2]
        exact mul_le_mul_of_nonneg_right h (Rows.dNonneg m _ _)
      exact margins k ((half_pos hr).trans_le (radii m gap.2).1) hr gap.1 gap.2 path mix
  · next h =>
      have k : d o a ≤ d o b := by
        rw [m.comm o a,line.1,line.2]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (Rows.dNonneg m _ _)
      exact margins k ((half_pos hr).trans_le (radii m gap.1).1) hr gap.2 gap.1
        (by linarith only [path]) (by linarith only [mix])

end InsertRows
