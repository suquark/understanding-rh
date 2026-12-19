import RH.Geometry.Reflection.Comparisons.FitMul
universe u
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window
open scoped Classical
open Filter Topology
noncomputable section
namespace ShortMirror
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
variable {K S : Type} [Field K]

/-- Only product and power charges are used on the linear parts of a test. -/
structure Meter {Ω : Type*} (G : Filter Ω) (p : Ω → Obj K S → ℝ) : Prop where
  mul {x y : Obj K S} : x ≠ 0 → y ≠ 0 → ∀ᶠ i in G, p i (x*y) = p i x+p i y
  pow {x : Obj K S} : x ≠ 0 → ∀ n : ℕ, ∀ᶠ i in G, p i (x^n) = n * p i x

variable {Ω : Type*} {G : Filter Ω}
lemma readings (J : Ice G K) (g : S → Plane) :
    Meter G (fun i x => J.score i (Obj.map g x)) where
  mul hx hy := by
    simp only [map_mul]
    exact J.score_mul (by simpa using hx) (by simpa using hy)
  pow hx n := by
    simp only [map_pow]
    exact J.score_pow (by simpa using hx) _

lemma differences {I : Type} [Fintype I] [DecidableEq I] {p : Ω → Obj K S → ℝ}
    (M : Meter G p) {a : Obj K S} (na : a ≠ 0) {v : I → Obj K S} (hv : ∀ i, v i ≠ 0)
    (k : ℕ) (m : I → ℕ) (i : I) :
    let b := fun j => v j^k * a^(m j)
    let x := ∏ j, b j
    let r := ∏ j ∈ Finset.univ.erase i, b j
    ∀ᶠ u in G, p u (r * v i^(2*k)) - p u x = k*p u (v i) - m i * p u a ∧
      p u (r * a^(2*m i + 2)) - p u x = (m i+2:ℝ)*p u a - k*p u (v i) := by
  intro b x r
  have bn (i) : b i ≠ 0 := mul_ne_zero (pow_ne_zero _ (hv _)) (pow_ne_zero _ na)
  have nr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => bn j
  have e : r * b i = x := Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  rw [← e]
  filter_upwards [M.mul nr (bn i),M.mul (pow_ne_zero k (hv i)) (pow_ne_zero (m i) na),
    M.mul nr (pow_ne_zero (2*k) (hv i)), M.mul nr (pow_ne_zero (2*m i + 2) na),
    M.pow (hv i) k,M.pow (hv i) (2*k),M.pow na (m i),M.pow na (2*m i+2)] with t u w h j z y l r'
  rw [u]
  unfold b
  rw [w,h,j,z,y,l,r']
  push_cast
  constructor <;> ring

open FiniteMirror.SingleFlag
def overhead (a b : Plane) (s : Finset (Finset Plane)) :=
  2*dist a b + Nat.clog 2 (Fintype.card (Option (↥s × Bool))) * Flat.width (Finset.univ.image (place a b s))

end ShortMirror
