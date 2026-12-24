module
public import RH.Digits.Recovery.Columns.Selector
import Mathlib.Tactic.Linarith
import RH.Prices.Views.Pure

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open MvPolynomial Graded
open scoped Classical
namespace UniformDigits.BinomialRead.Columns

variable {L I : Type} [Fintype I]
    (V : View Plane L) (row : I → Pair) (p : I → Plane) (a : I → ℝ)
    (z : I → L → ZMod 2)

abbrev table : Bose (ZMod 2) L I where
  label := V
  row := row
  I := I
  loc i := ⟨p i,-a i⟩
  tap i := Signal.C (z i) + Signal.var i

def valueAt (z : I → L → ZMod 2) (l : L) (i : I) : Poly I := C (z i l) + X i

theorem applied (d : Exp I) (l : L) :
    (table V row p a z).powers d l = ∏ i, valueAt z l i ^ d i := by
  unfold Bose.powers
  rw [Finsupp.prod_fintype _ _ (by intro; exact pow_zero _),Finset.prod_apply]
  exact Finset.prod_congr rfl fun i _ => Pi.pow_apply _ _ _

theorem charge (t : ℝ) (d : Deg I I) :
    ((table V row p a z).graded t).score d =
      (-Finsupp.weight a d.2 - Finsupp.weight (fun i => (row i).b) d.1)/t := by
  simp only [Bose.graded, Bose.score, table,
    Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,mul_neg, Finset.sum_neg_distrib]
  rfl

section
omit [Fintype I]
variable (S : I → Prop)

def outside (S : I → Prop) (d : Exp I) := d.filter fun i => ¬S i

theorem split (d : Exp I) : d.filter S + outside S d = d :=
  d.filter_add_filter_not S

theorem project (d : Exp I) : (d.filter S).filter S = d.filter S := by
  ext i
  by_cases h : S i <;> simp [h]

theorem off (d : Exp I) : (outside S d).filter S = 0 := by
  ext i
  by_cases h : S i <;> simp [outside,h]

def rest (S : I → Prop) (d : Deg I I) : Deg I I := (d.1, outside S d.2)

def kernel (S : I → Prop) (P : Poly I) (d e : Deg I I) : ZMod 2 :=
  if rest S d = rest S e then AddMonoidAlgebra.coeff P (d.2.filter S) else 0

def put (S : I → Prop) (e : Deg I I) (m : Exp I) : Deg I I :=
  (e.1, m + outside S e.2)

theorem put_inj (e : Deg I I) : Function.Injective (put S e) :=
  fun _ _ h => add_right_cancel (congrArg Prod.snd h)

theorem kernel_ne {P : Poly I} {d e : Deg I I} (h : kernel S P d e ≠ 0) :
    put S e (d.2.filter S) = d ∧ (d.2.filter S) ∈ P.support := by
  unfold kernel at h
  split at h
  · rename_i hd
    have h1 : d.1 = e.1 := (Prod.mk.inj hd).1
    have h2 : outside S d.2 = outside S e.2 := congrArg (fun x : Deg I I => x.2) hd
    exact ⟨Prod.ext h1.symm (by change d.2.filter S + outside S e.2 = d.2
                                rw [← h2,split]), mem_support_iff.mpr h⟩
  exact (h rfl).elim

theorem kernel_put {m : Exp I} (P : Poly I) (hm : m.filter S = m) (e : Deg I I) :
    kernel S P (put S e m) e = AddMonoidAlgebra.coeff P m := by
  have ht : (m + outside S e.2).filter S = m := by rw [Finsupp.filter_add,hm,off,add_zero]
  have he : rest S (put S e m) = rest S e := by
    refine Prod.ext rfl ?_
    apply add_left_cancel (a:=m)
    exact (congrArg (· + outside S (m + outside S e.2)) ht.symm).trans (split S _)
  rw [kernel, ite_eq_left he]
  exact congrArg (AddMonoidAlgebra.coeff P) ht

end
variable (S : I → Prop)

theorem kernel_pure (W : View Plane L) (c : I → ℝ) (y : I → L → ZMod 2) (t : ℝ)
    (v : Plane) (hv : ∀ i, S i → p i = v) (P : Exp I → ZMod 2 → Poly I) :
    let T := (table V row p a z).graded t
    let T' := (table W row p c y).graded t
    (T.label.center.prod (T.degreeView.prod (T'.degreeView.prod (View.atom v (ZMod 2))))).Pure
      (fun x => kernel S (P (x.2.2.1.2.filter S) x.2.2.2) x.2.1 x.2.2.1) := by
  intro T T'
  let R := T.label.center.prod (T.degreeView.prod (T'.degreeView.prod (View.atom v (ZMod 2))))
  have hr (s : Plane) (d e : Deg I I) (h : T.degreeView.rel s d e) :
      T.degreeView.rel s (rest S d) (rest S e) := by
    refine ⟨h.1,fun i hi => ?_⟩
    change outside S d.2 i = outside S e.2 i
    simp only [outside,Finsupp.filter_apply,show d.2 i = e.2 i from h.2 i hi]
  have hp : R.Pure (fun x => if rest S x.2.1 = rest S x.2.2.1 then (1:(ZMod 2)) else 0) :=
    View.pure_eq T.degreeView_separates
      (fun s _ _ h => hr s _ _ h.2.1) (fun s _ _ h => hr s _ _ h.2.2.1)
  have ha (d e : Deg I I) (h : T.degreeView.rel v d e) : d.2.filter S = e.2.filter S := by
    ext i
    by_cases hi : S i
    · simp only [Finsupp.filter_apply,ite_eq_left hi]
      exact h.2 i (hv i hi).symm
    simp [hi]
  have hq : R.Has v (fun x => AddMonoidAlgebra.coeff
      (P (x.2.2.1.2.filter S) x.2.2.2) (x.2.1.2.filter S)) := by
    intro x y h
    dsimp only
    rw [ha _ _ h.2.1, ha x.2.2.1 y.2.2.1 h.2.2.1, show x.2.2.2 = y.2.2.2 from h.2.2.2 rfl]
  exact (hp.mul hq.pure).congr fun x => by simp only [kernel,ite_mul,one_mul,zero_mul]

end UniformDigits.BinomialRead.Columns
end
