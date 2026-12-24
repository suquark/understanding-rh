module
public import RH.Prices.WireGrid.Second.ShiftSlots
import Mathlib.Tactic.Ring

/-! Choose the two prices before any row is known. The m entries for
the line's own direction and the one variable entry all use the
matching ends. Every other entry is common to the two lists. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace FiniteStock.Shifts.Second
variable {ι I : Type} {n m : ℕ} [Fintype ι] [Nonempty ι]

def arm (R : Chart ι I n) (A : Arms ι I) (c : Cell ι m) (x : I) (v : Far.End ι) :=
  ∑ q : Slot ι m, (A.rho (column R c x q) v : ℝ)

omit [Nonempty ι] in
private theorem exceptional (d : ι × ι) (u v : ℝ) :
    (∑ f, if f = d then u else v) = ((Fintype.card (ι × ι):ℝ)-1)*v+u := by
  have h (f : ι × ι) :
      (if f = d then u else v) = v + (if f = d then u-v else 0) := by
    split <;> ring
  simp only [h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring

private def estimate (e : ι × ι) (u v : ℝ) : Slot ι m → ℝ
  | .inl (d,_) => if d = e then u else v
  | .inr d => if d = Classical.arbitrary _ then u else v

theorem arms_add (R : Chart ι I n) (A : Arms ι I) (e : ι × ι) (j : Face e m) :
    arm R A (line e j 0) (R.left e) (e,false) +
    arm R A (line e j (Fin.last m)) (R.right e) (e,true) ≤
      (m+1:ℝ)*A.bill R e := by
  let u := (A.rho (some (R.left e)) (e,false):ℝ) + A.rho (some (R.right e)) (e,true)
  let v := (A.cap e:ℝ)
  have common (x) : (A.rho x (e,false):ℝ) + A.rho x (e,true) ≤ v := by
    unfold v
    exact_mod_cast A.joint x e
  rw [arm,arm,←sum_add_distrib]
  refine (sum_le_sum (g:=estimate e u v) ?_).trans_eq ?_
  · rintro (⟨d,i⟩|d) _
    · by_cases hd : d = e
      · subst d
        simp [column,fill,special,line,estimate,i.isLt,u]
      simp only [column,special,Sum.inl_ne_inr,ite_false,fill,line,dite_eq_right hd,
        estimate,ite_eq_right hd]
      exact common _
    · by_cases hd : d = Classical.arbitrary (ι × ι)
      · simp [column,special,estimate,hd,u]
      simp only [column,special,Sum.inr.injEq,ite_eq_right hd,estimate,fill]
      exact common _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [estimate,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,exceptional]
  simp only [u,v,Arms.bill,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_one]
  ring

end FiniteStock.Shifts.Second
end
