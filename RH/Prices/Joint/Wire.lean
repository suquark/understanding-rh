module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Joint.Rates
public import RH.Prices.Interpolate.ExactLift
public import RH.Prices.Interpolate.Corners
public import RH.Tensor.Cost.Sum
import Mathlib.Tactic.Linarith

/-! Read distances directly on each row. Powers of a wire need only
the bound on that fixed bit, with no common limiting metric. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open ShortFit Filter Real Unfixed InsertRows
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet.Dynamic
variable {K I : Type} [Field K] {F : Filter (Obj K I → ℝ)}

def fee (p : Obj K I → ℝ) (i j : I) := distTable p i j / log 2

lemma fee_between {p : Obj K I → ℝ} {x y z : I} {t : ℝ}
    (h : Between (distTable p) x y z t) :
    Pose.Between (fee p) x y z t := by
  simp only [Pose.Between,fee,h.1,h.2,mul_div_assoc,and_self]

/-- A test with n copies rounds the logarithm of the alphabet size to
within one bit. Choose n using just the bound on the shared binary label. -/
lemma label_close (law : Sheet F id) (cap : Bounded F) {J : Type} [Finite J] (g : J → I)
    (U : Type) [Finite U] [Nonempty U] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in F, |p (Raw.label K g U).obj - p (Raw.label K g (Fin 2)).obj * bits U| ≤ δ := by
  let x := (Raw.label K g U).obj
  let z := (Raw.label K g (Fin 2)).obj
  obtain ⟨b,hb⟩ := cap z
  obtain ⟨n,big⟩ := exists_nat_gt (|b|/δ)
  have hn : (0:ℝ) < n := lt_of_le_of_lt (by positivity) big
  have wide := (le_abs_self b).trans ((div_lt_iff₀ hδ).mp big).le
  let m := ⌊n * bits U⌋₊
  have lo : (m:ℝ) ≤ n * bits U := Nat.floor_le (mul_nonneg hn.le (bits_nonneg _))
  have hi : n * bits U ≤ m+1 := (Nat.lt_floor_add_one _).le
  have first : (x^n).Res (z^m) := by
    unfold x z
    rw [Raw.label_pow,Raw.label_pow]
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two] using lo
  have second : (z^(m+1)).Res (x^n) := by
    unfold x z
    rw [Raw.label_pow,Raw.label_pow]
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two] using hi
  filter_upwards [hb,law.nonneg z,law.res first,law.res second,law.pow x n,
    law.pow z m,law.pow z (m+1)] with p h nonneg r s px pz pz'
  simp only [id_eq] at nonneg r s px pz pz'
  rw [px,pz] at r
  rw [px,pz',Nat.cast_succ] at s
  change |p x - p z * bits U| ≤ δ
  rw [←mul_le_mul_iff_right₀ hn,←abs_of_pos hn,←abs_mul,abs_of_pos hn,abs_le]
  constructor <;> linarith only [h,wide,r,s,mul_le_mul_of_nonneg_right lo nonneg,
    mul_le_mul_of_nonneg_right hi nonneg]

lemma edge_close (law : Sheet F id) (cap : Bounded F) (i j : I)
    (U : Type) [Finite U] [Nonempty U] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in F, |p (Raw.edge K i j U).obj - fee p i j * log (Nat.card U)| ≤ δ := by
  let g : Bool → I := fun k => if k then j else i
  filter_upwards [label_close law cap g U hδ] with p h
  rw [fee,distTable,Raw.edge_label,Raw.edge_label,div_mul_eq_mul_div,mul_div_assoc]
  exact h

lemma edge_scaled (law : Sheet F id) (cap : Bounded F) (i j : I)
    (U : Type) [Finite U] [Nonempty U] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in F, |log 2 * p (Raw.edge K i j U).obj - distTable p i j * log (Nat.card U)| ≤ δ := by
  have pos : 0 < log 2 := Real.log_pos (by norm_num)
  filter_upwards [edge_close law cap i j U (div_pos hδ pos)] with p near
  have h := (le_div_iff₀' pos).mp near
  rw [←abs_of_pos pos,←abs_mul,mul_sub,←mul_assoc _ (fee p i j),fee,
    mul_div_cancel₀ _ pos.ne'] at h
  exact h

end Certified.Kit.LocalSheet.Dynamic
end
