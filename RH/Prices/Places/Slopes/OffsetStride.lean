module
public import RH.Prices.Places.Slopes.OffsetRoom
public import RH.Bounds.PrimePowers.Gain.Slices
import all RH.Bounds.PrimePowers.Gain.Slices
public import RH.Bounds.PrimePowers.Gain.Variation
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Bound the number of steps without estimating the surplus itself.
After cancellation the only ratio involving it is (h+2τ)/τ. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain
namespace ExactPrice.Offset.SlopeStep
open High.History

def requested (B H M D r e : ℚ) : ℚ :=
  max (B*M*(H+2)/r) (2*B^2*M*D*(H+2)^2*M/(r^2*e))

lemma sufficient {P h τ M D r : ℝ} {B H M₀ D₀ r₀ e : ℚ}
    (hp : 0 ≤ P) (p : P ≤ B) (hh : 0 ≤ h) (h' : h ≤ H) (ht : 1 ≤ τ)
    (m : 0 ≤ M) (m' : M ≤ M₀) (d : 0 ≤ D) (d' : D ≤ D₀) (y : 0 < (r₀:ℝ))
    (r' : (r₀:ℝ) ≤ r) (he : 0 < (e:ℝ)) :
    need P (h+τ+τ) τ M D r (τ * e) ≤ (requested B H M₀ D₀ r₀ e:ℝ) := by
  let G := h + τ + τ
  have tp := zero_lt_one.trans_le ht
  have gp : 0 ≤ G/τ := div_nonneg (by unfold G; positivity) tp.le
  have ratio : G/τ ≤ (H:ℝ)+2 := by
    rw [div_le_iff₀ tp]
    have h'' : h ≤ H * τ := h'.trans (le_mul_of_one_le_right (hh.trans h') ht)
    unfold G
    linarith only [h'']
  have mp := m.trans m'
  have dp := d.trans d'
  have bp := hp.trans p
  have rp := y.trans_le r'
  have gp' := gp.trans ratio
  unfold need requested
  push_cast
  apply max_le_max
  · calc
      _ = P*M*(G/τ)/r := by unfold G; ring
      _ ≤ _ := by gcongr
  · calc
      _ = 2*P^2*M*D*(G/τ)^2*(M-1)/(r^2*(e:ℝ)) := by
        unfold G
        field_simp
      _ ≤ 2*P^2*M*D*(G/τ)^2*M/(r^2*(e:ℝ)) := by gcongr; linarith only
      _ ≤ _ := by gcongr

def ask (t : Book) (A N H M l k : ℕ) : ℚ :=
  requested (cap t) H M (l * (cap t / cut t)) (reserve t A N) (slice k)

variable {t : Book} {A N H M M₀ k : ℕ} {P h τ r : ℝ}

lemma ask_ok {I : Type} [Fintype I] (d : I → ℝ)
    (ha : 0 < A) (m : M ≤ M₀) (hp : 0 ≤ P) (p : P ≤ cap t)
    (hh : 0 ≤ h) (h' : h ≤ H) (ht : 1 ≤ τ)
    (l : ∀ j, (cut t:ℝ) ≤ d j) (r' : (reserve t A N:ℝ) ≤ r) :
    need P (h+τ+τ) τ M (∑ j, P / d j) r (τ * (slice k:ℝ)) ≤
      (ask t A N H M₀ (Fintype.card I) k:ℝ) := by
  have cp := cut_pos t
  have dm j := cp.trans_le (l j)
  apply sufficient hp p hh (by exact_mod_cast h') ht (Nat.cast_nonneg _) (by exact_mod_cast m)
    (Finset.sum_nonneg (fun j _ => div_nonneg hp (dm j).le)) _ (reserve_pos ha t N) r'
    (slice_pos k)
  push_cast
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  have nonneg := hp.trans p
  gcongr
  exact l j

end ExactPrice.Offset.SlopeStep
end
