module
public import RH.Supplement.Residues.LiftDilation
public import RH.Digits.Residues.Rules.IndexDiagonal
public import RH.Geometry.Width.WidthBounds

/-! Two independently budgeted errors: computing the width, then solving
the system. They sum to less than 1/(d+1) at the stated precision. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open PriceDescent RationalRead
attribute [local instance] nf pb
namespace Diagonal

variable {m : ℕ} (q : Nat.Primes) (u : Fin m → Grid) (k : ℕ) [NeZero k] (d : ℕ)
open RationalWidth

def box : Request q.val :=
  let z := value (liftOf (labelColumn q.val u k))
  let ab := enclose (points u) (k*(2*d+2))
  (Test.le ((Lin.log k).mul ab.1) z).both (Test.le z ((Lin.log k).mul ab.2))

theorem box_ok (x : Reading → ℝ) (v : Lift q.val → ℝ) (δ : ℝ) :
    (box q u k d).holds δ (Sum.elim x v) ↔
      let ab := enclose (points u) (k*(2*d+2))
      (ab.1:ℝ) * Real.log k - v (liftOf (labelColumn q.val u k)) ≤ δ ∧
      v (liftOf (labelColumn q.val u k)) - (ab.2:ℝ) * Real.log k ≤ δ := by
  simp only [box,Test.holds,Test.le_ok,Lin.log,Lin.eval,value,Amount.val_nat,Sum.elim_inr]

theorem legal [NeZero m] (hu : Function.Injective u) : Work.trueFor q (box q u k d) := by
  intro δ hd
  have h : ((points u).image Survey.site).Nonempty :=
    (Finset.univ_nonempty.image u).image Survey.site
  filter_upwards [(Work.reference q).sheet.exact_header (Fin k) _ h] with z hz
  rw [box_ok]
  dsimp only [Function.comp_apply]
  rw [liftOf_name,identifies_set _ _ _ hu,hz,Nat.card_fin]
  obtain ⟨lo,hi,_⟩ := enclose_spec (points u) (k*(2*d+2))
  exact ⟨(sub_nonpos.mpr (mul_le_mul_of_nonneg_right lo (Real.log_natCast_nonneg _))).trans hd.le,
    (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hi (Real.log_natCast_nonneg _))).trans hd.le⟩

theorem width_error :
    let ab := enclose (points u) (k*(2*d+2))
    ((ab.2:ℝ) - ab.1) * Real.log k < 1/((2:ℝ)*d+2) := by
  intro ab
  have e : (ab.2:ℝ) - ab.1 < 1 / ((k:ℝ)*(2*d+2)+1) := by
    have h0 := (Rat.cast_lt (K:=ℝ)).mpr (enclose_spec (points u) (k*(2*d+2))).2.2
    push_cast at h0
    exact h0
  have h : 0 ≤ (ab.2:ℝ) - ab.1 :=
    sub_nonneg.mpr ((enclose_spec (points u) (k*(2*d+2))).1.trans
      (enclose_spec (points u) (k*(2*d+2))).2.1)
  have kpos : (0:ℝ) < k := by exact_mod_cast (NeZero.pos k)
  calc
    _ ≤ ((ab.2:ℝ) - ab.1) * k := mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos kpos).trans (sub_le_self _ zero_le_one)) h
    _ < 1 / ((k:ℝ)*(2*d+2)+1) * k := mul_lt_mul_of_pos_right e kpos
    _ < _ := by rw [div_mul_eq_mul_div,one_mul,div_lt_div_iff₀ (by positivity) (by positivity)]
                linarith

theorem estimate (x : Reading → ℝ) (v : Lift q.val → ℝ)
    (ok : (box q u k d).holds (Grid.rounding (2*d+1)).val (Sum.elim x v)) :
    |v (liftOf (labelColumn q.val u k)) - Flat.width ((points u).image Survey.site) * Real.log k| <
      1/((d:ℝ)+1) := by
  obtain ⟨a,b⟩ := (box_ok ..).mp ok
  have h := (Grid.rounding_spec (2*d+1)).2
  have e := width_error u k d
  have hs : (Grid.rounding (2*d+1)).val ≤ 1/((2:ℝ)*d+2) := by
    convert h using 2
    push_cast
    ring
  have gap : 1/((d:ℝ)+1) = 2 * (1/(2*d+2)) := by field_simp
  obtain ⟨lo,hi,_⟩ := enclose_spec (points u) (k*(2*d+2))
  rw [abs_lt,gap]
  have c := mul_le_mul_of_nonneg_right lo (Real.log_natCast_nonneg k)
  have f := mul_le_mul_of_nonneg_right hi (Real.log_natCast_nonneg k)
  constructor <;> linarith only [a,b,c,f,e,hs]

end Diagonal
end ExactPrice.Residue.Room
end
