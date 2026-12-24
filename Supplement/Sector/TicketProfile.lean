import Supplement.Sector.TicketScale

/-! A tap contributes its own intercept. The row degree subtracts the
row intercept. The two negative scores have separate magnitudes. -/
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open UniformDigits UniformDigits.Whole.End UniformDigits.BinaryCompute UniformDigits.BinomialRead
open OneTarget ExactPrice

namespace TicketAmounts

def site (x : ℚ) : Fin 2 → ℚ := ![x,0]

lemma site_real (x : ℚ) : Survey.site (site x) = (x:ℝ) • axis := by
  ext i
  fin_cases i <;> simp [site,Survey.site]

def score (x : ℚ) (D : ℕ) (b : ℚ) (hb : 1 < b) : Amount :=
  Amount.scale (-x*D) (ExactAmounts.amount b (zero_lt_one.trans hb))

lemma Match.scores {s : Shape} {r h : Pair} (m : Match s r h) (D : ℕ) (b : ℚ) (hb : 1 < b) :
    Survey.site (site s.tap) = h.site ∧ Survey.site (site s.row) = r.site ∧
    (score s.front D b hb).val = h.b / ExactAmounts.temp D b ∧
    (score s.back D b hb).val = -r.b / ExactAmounts.temp D b := by
  have eq (x : ℚ) : (score x D b hb).val = -(x:ℝ)/ExactAmounts.temp D b := by
    rw [← Rat.cast_neg]
    exact (ExactAmounts.exact_score hb (-x)).symm
  simp only [site_real,m.tap,m.row,m.front,m.back,eq,and_self]

variable (v : Params) (n : ℕ) (T : Restart.Table)

def profile (s : LayerScale) (w : ℕ) : TicketInput.Profile (Axis v n T w) where
  tap d := site (shape v n T s.H w d).tap
  row d := site (shape v n T s.H w d).row
  tapCost d := score (shape v n T s.H w d).front (denominator s.H) _ (u_gt v n T s w)
  rowCost d := score (shape v n T s.H w d).back (denominator s.H) _ (u_gt v n T s w)

variable {outer core : Band} (reg : RegularL v.b v.m v.q outer core)
    (ht : Restart.Prints T outer) (s : LayerScale) (w : ℕ)

theorem names :
    (profile v n T s w).Names (k v n T s w)
      (Rows.row (Single.plan v n reg) n w s.H ∘ rowEquiv v n T reg ht w)
      (Rows.loc (Single.plan v n reg) n w s.H ∘ rowEquiv v n T reg ht w) :=
  fun d => (matches_shape v n T reg ht s.H w d).scores
    (denominator s.H) _ (u_gt v n T s w)

end TicketAmounts
