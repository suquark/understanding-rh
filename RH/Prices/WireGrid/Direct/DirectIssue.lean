module
public import RH.Prices.WireGrid.Direct.DirectStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An issued expression consists of the prescribed spectator and the
chosen word. Restrict both together in each column. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open TensorHeight.Spool TensorHeight.Request
open scoped Classical Pointwise
namespace FiniteStock.Direct
variable {K P S T : Type} [Field K] [NumberField K] [TensorHeight.Rows K]
  [Fintype P] {d : Tariff K S} {χ : P → T → S} {i : S → T}
  {x : Obj K T} {s : Obj K S} {a b c e : ℝ} {r : ℚ} {J : ℕ}

lemma admitted {R : Program (Obj.map i s) a} {X : Program x b}
    (keep : ∀ p, Function.LeftInverse (χ p) i)
    (plain : Plain R) (fee : Bill d χ r X (J*c)) (hj : 0 < J) (low : J*a+b ≤ e) :
    (((R.pow hj).mul X).mono low).accepted J (bank d χ r s c) := by
  rintro n hn t ⟨k,l⟩ y live rel
  let U := R.tree.rows (J*n)
  let V := X.tree.rows n
  erw [merge_obj (R.L.pow J) X.L _ V t k l, repeat_obj R.L J n U t k] at rel
  obtain ⟨zero,spectator⟩ := plain (J*n) (Nat.mul_pos hj hn) t k
  obtain ⟨w,cost,pay⟩ := fee n hn t l (right_ne_zero_of_mul (rel.ne live))
  change issued d χ r s c (n*J) (U.grade t k + V.grade t l) y
  change U.grade t k = 0 at zero
  rw [zero,zero_add]
  refine ⟨w,?_,fun p => ?_⟩
  · rw [Nat.cast_mul,mul_assoc]; exact cost
  have avail := spectator.map (χ p)
  rw [map_pow,Obj.leftInverse_map (keep p), show s^(J*n)=s^(n*J) by rw [Nat.mul_comm]] at avail
  have out := rel.map (χ p)
  rw [map_mul] at out
  have first : CertifiedOrder {Obj.map (χ p) (U.obj (R.L.pow (J*n)) t k)} {s^(n*J)} :=
    Dominated.tx (by rintro _ rfl; exact ⟨_,rfl,avail⟩)
  exact CertifiedOrder.trans (Dominated.tx (by rintro _ rfl; exact ⟨_,rfl,out⟩))
    (combine first (pay p))


variable {U : Menu K T} {l m b₀ k : ℕ} {q H : ℝ}

def units (i : S → T) (J : ℕ) (hs : s ≠ 0) (m : ℕ) (U : Menu K T) : Menu K T :=
  Menu.single ((Obj.map i s)^J) (pow_ne_zero _ (by simpa using hs)) * U^m

set_option maxHeartbeats 600000 in
lemma funded_print [Fintype T]
    (keep : ∀ p, Function.LeftInverse (χ p) i)
    (hs : s ≠ 0) (hj : 0 < J) (hm : 0 < m) (hb : 0 < b₀)
    (height : 2*(k:ℝ)+Reserve.cost s / total K ≤ H)
    (pay : ∀ x ∈ U, ∃ X : Program x (J*(-H)),
      Bill d χ r X (Fintype.card P * (J:ℝ) * q))
    (l : ℕ) (hl : 0 < l) (R : Raw K T)
    (h : (l,R.obj) ∈ Packets (units i J hs (b₀*m) U : Set (Obj K T))) {k' : ℕ} (hk : 0 < k') :
    printable (bank d χ r s (Fintype.card P * (m:ℝ) * (b₀*q))) (-2*(k:ℝ)) (Nat.mul_pos hj hl) hk R := by
  obtain ⟨y,hy,rel⟩ := h
  rw [units,Menu.coe_mul,Menu.coe_pow,Menu.coe_single,mul_pow,Set.singleton_pow,
    ←pow_mul,←pow_mul] at hy
  obtain ⟨_,rfl,z,hz,rfl⟩ := hy
  change z ∈ (U : Set (Obj K T)) ^ (b₀*m*l) at hz
  obtain ⟨X,fee⟩ := repetitions (x:=z) (U:=(U : Set (Obj K T))) pay (Nat.mul_pos (Nat.mul_pos hb hm) hl) hz
  have eq : (↑(b₀*m*l:ℕ):ℝ)*(Fintype.card P*(J:ℝ)*q) =
      (↑(J*l:ℕ):ℝ)*(Fintype.card P*(m:ℝ)*(b₀*q)) := by push_cast; ring
  rw [eq] at fee
  obtain ⟨Y,base⟩ := reserve i s
  have hH : 0 ≤ H := le_trans (by have := total_pos (K:=K); positivity) height
  have low : (↑(J*l:ℕ):ℝ)*(Reserve.cost s / total K) + (↑(b₀*m*l:ℕ):ℝ)*(J*(-H)) ≤
      (↑(J*l:ℕ):ℝ)*(-2*(k:ℝ)) := by
    have one : (1:ℝ) ≤ (b₀:ℝ)*m := by exact_mod_cast Nat.mul_pos hb hm
    have extra := mul_le_mul_of_nonneg_right one hH
    push_cast
    linarith only [mul_le_mul_of_nonneg_left height (show 0 ≤ (J:ℝ)*l by positivity),
      mul_le_mul_of_nonneg_left extra (show 0 ≤ (J:ℝ)*l by positivity)]
  let := Fintype.ofFinite R.X
  refine ⟨_,_,admitted keep base fee (Nat.mul_pos hj hl) low,?_⟩
  exact Program.fits_of_res _ _ _ _ rel

end FiniteStock.Direct
end
