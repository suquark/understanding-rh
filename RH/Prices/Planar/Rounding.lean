module
public import RH.Prices.Planar.Dimensions

@[expose] public section
/-! The two outer dimensions increase by at most one bit each.
Increase both inner dimensions by at least two bits before rounding. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter ShortFit Unfixed
open scoped Classical
noncomputable section
namespace FiniteRoutes

def outer (N t : ℝ) := ⌊N*t⌋₊ + 1
def inner (N v : ℝ) := ⌊N*v⌋₊ + 3

theorem outer_lo (N t : ℝ) : N*t - 1 ≤ (outer N t : ℝ) - 1 := by
  unfold outer
  push_cast
  linarith only [Nat.lt_floor_add_one (N*t)]

theorem outer_hi {N t : ℝ} (hp : 0 ≤ N) (ht : 0 ≤ t) :
    (outer N t : ℝ) ≤ N*t + 1 := by
  unfold outer
  push_cast
  exact add_le_add_left (Nat.floor_le (mul_nonneg hp ht)) _

theorem inner_lo (N v : ℝ) : N*v + 2 ≤ (inner N v : ℝ) := by
  unfold inner
  push_cast
  linarith only [Nat.lt_floor_add_one (N*v)]

theorem inner_hi {N v : ℝ} (hp : 0 ≤ N) (hv : 0 ≤ v) :
    (inner N v : ℝ) ≤ N*v + 3 := by
  unfold inner
  push_cast
  exact add_le_add_left (Nat.floor_le (mul_nonneg hp hv)) _

theorem rounded_area {N t u v r : ℝ} (hp : 0 ≤ N)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (area : 2*(t^2+u^2) ≤ v^2+r^2) :
    2*((outer N t)^2 + (outer N u)^2) ≤ (inner N v)^2 + (inner N r)^2 := by
  have wides : t+u ≤ v+r := by
    apply le_of_sq_le_sq _ (add_nonneg hv hr)
    linarith only [sq_nonneg (t-u),area,mul_nonneg hv hr]
  have rounded : 2*((outer N t : ℝ)^2 + (outer N u : ℝ)^2) ≤
      (inner N v : ℝ)^2 + (inner N r : ℝ)^2 := by
    have a := pow_le_pow_left₀ (Nat.cast_nonneg _) (outer_hi hp ht) 2
    have b := pow_le_pow_left₀ (Nat.cast_nonneg _) (outer_hi hp hu) 2
    have c := pow_le_pow_left₀ (by positivity) (inner_lo N v) 2
    have e := pow_le_pow_left₀ (by positivity) (inner_lo N r) 2
    linarith only [a,b,c,e,mul_le_mul_of_nonneg_left area (sq_nonneg N),
      mul_le_mul_of_nonneg_left wides hp]
  exact_mod_cast rounded

variable {S : Type}
lemma inner_cost {d : Distance S} (ps : IsPseudo d) {H : ℝ} (cap : ∀ i j, d i j ≤ H)
    (x y z w p q : S) {N t u v : ℝ} (hp : 0 ≤ N) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cost d x y z w p q ((outer N t : ℝ)+2) ((outer N u : ℝ)+2) ((inner N v : ℝ)+2) ≤
      N * cost d x y z w p q t u v + 17*H := by
  unfold cost
  have a := mul_le_mul_of_nonneg_right (outer_hi hp ht)
    (add_nonneg (ps.nonneg x p) (ps.nonneg y q))
  have b := mul_le_mul_of_nonneg_right (outer_hi hp hu)
    (add_nonneg (ps.nonneg z p) (ps.nonneg w q))
  have c := mul_le_mul_of_nonneg_right (inner_hi hp hv) (ps.nonneg p q)
  linarith only [a,b,c,cap x p,cap y q,cap z p,cap w q,cap p q]

lemma outer_cost {d : Distance S} (ps : IsPseudo d) {H : ℝ} (cap : ∀ i j, d i j ≤ H)
    (x y z w : S) (N t u : ℝ) :
    N*(t*d x y + u*d z w) - 2*H ≤
      ((outer N t : ℝ)-1)*d x y + ((outer N u : ℝ)-1)*d z w := by
  linarith only [cap x y,cap z w,mul_le_mul_of_nonneg_right (outer_lo N t) (ps.nonneg x y),
    mul_le_mul_of_nonneg_right (outer_lo N u) (ps.nonneg z w)]

end FiniteRoutes
