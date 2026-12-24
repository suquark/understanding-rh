module
public import RH.Digits.Recovery.Columns.Blocks
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open MvPolynomial Graded
open scoped Classical
namespace UniformDigits.BinomialRead.Columns

variable {I : Type} [Fintype I] {S : I → Prop} {a w c : I → ℝ} {E : ℝ}

def bill (S : I → Prop) (E : ℝ) : ℝ :=
  ((Finset.univ.filter S).card + (1:ℝ)) * E

theorem weight_part (S : I → Prop) (w : I → ℝ) (d : Exp I) :
    Finsupp.weight w (d.filter S) = ∑ i ∈ Finset.univ.filter S, d i * w i := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp), Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : S i <;>
    simp [h,nsmul_eq_mul]

theorem Compatible.polynomial (h : Compatible S a w c E) (d : Exp I) (q : ZMod 2) :
    ∃ P : Poly I, Pay S a (Finsupp.weight c (d.filter S) + bill S E) P ∧
      ∀ (f : I → Poly I) (z : ZMod 2), (∀ k, S k → f k = C z + X k) →
        IsFace w (Finsupp.weight w (d.filter S)) (bind₁ f P)
          (if z=q then ∏ i ∈ Finset.univ.filter S, X i ^ d i else 0) := by
  obtain ⟨i,hi⟩ := h.inhabited
  obtain ⟨_,_,u,_,hub,_,_⟩ := h.neighbor i hi
  have hai : a i ≤ E := (le_mul_of_one_le_left (h.positive i hi).1.le
    (one_le_pow₀ (by norm_num))).trans hub
  let s := Finset.univ.filter S
  have each (k : I) (hk : k ∈ s) := h.single k (Finset.mem_filter.mp hk).2 (d k)
  choose! R hpay hface using each
  let B := C (1+q) + X (R:=(ZMod 2)) i
  refine ⟨B * ∏ k ∈ s, R k, ?_, ?_⟩
  · have bp : Pay S a E B :=
      ((Pay.const S a (1+q)).mono ((h.positive i hi).1.le.trans hai)).add
        ((Pay.var S a i hi).mono hai)
    apply (bp.mul (Pay.prod hpay)).mono
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,weight_part]
    unfold bill s
    exact le_of_eq (by ring)
  intro f z hf
  have hv : (1+q)+z = if z=q then 1 else (0:(ZMod 2)) := by
    have hx : ∀ a b : ZMod 2, (1+a)+b = if b=a then 1 else 0 := by decide
    exact hx q z
  have hb : IsFace w 0 (bind₁ f B) (C ((1+q)+z)) := by
    rw [show B = C (1+q) + X i from rfl, map_add, bind₁_C_right, bind₁_X_right,hf i hi,
      ←add_assoc,←map_add]
    simpa using (IsFace.const w ((1+q)+z)).add
      ((IsFace.var (K:=(ZMod 2)) w i).zero_lower (h.positive i hi).2)
  have he := hb.mul (face_prod (fun k hk => hface k hk f z hf))
  rw [map_mul,map_prod,weight_part]
  rw [zero_add,hv] at he
  split at he <;> simpa [*,s] using he

end UniformDigits.BinomialRead.Columns
end
