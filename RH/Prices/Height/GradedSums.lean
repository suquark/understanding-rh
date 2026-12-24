module
public import RH.Prices.Height.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Interval

/-! A finite sum of arrays with an integer exponent on each term.
In its tensor powers we group terms by the sum of these exponents.
The rule at a prime uses the ultrametric inequality. The real place
keeps the original array in one term. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor Finset
open scoped Classical

inductive GradedSum (K X : Type) where
  | atom (a : X → K) (e : ℤ)
  | join (l r : GradedSum K X)

namespace GradedSum
variable {K X : Type} [Field K] (q : GradedSum K X)

def value : GradedSum K X → X → K
  | .atom a _ => a
  | .join l r => l.value + r.value

def limit : GradedSum K X → ℕ
  | .atom _ e => e.natAbs
  | .join l r => max l.limit r.limit

def step {n : ℕ} (f : ℤ → (Fin n → X) → K) (j : ℤ)
    (x : Fin (n+1) → X) : GradedSum K X → K
  | .atom a e => a (x 0) * f (j-e) (fun i => x i.succ)
  | .join l r => step f j x l + step f j x r

/-- The coefficient of degree j in the n-fold tensor power. -/
def term (q : GradedSum K X) : (n : ℕ) → ℤ → (Fin n → X) → K
  | 0, j, _ => if j = 0 then 1 else 0
  | n+1, j, x => step (term q n) j x q

/-- Setting the variable equal to one recovers the full power. -/
lemma collect (n : ℕ) (s : Finset ℤ)
    (hs : ∀ i : ℤ, i.natAbs ≤ n*q.limit → i ∈ s) (x : Fin n → X) :
    ∑ j ∈ s, q.term n j x = tpow q.value n x := by
  induction n generalizing s with
  | zero => simp [term,hs 0 (by simp)]
  | succ n ih =>
    let y (i : Fin n) := x i.succ
    have h (r : GradedSum K X) (small : r.limit ≤ q.limit) :
        ∑ j ∈ s, step (q.term n) j x r = r.value (x 0) * tpow q.value n y := by
      induction r with
      | atom a e =>
        simp only [step,value,←mul_sum]
        congr 1
        have cover : ∀ i : ℤ, i.natAbs ≤ n*q.limit → i ∈ s.image (fun j => j-e) := by
          intro i hi
          refine mem_image.mpr ⟨i+e,hs _ ?_,add_sub_cancel_right _ _⟩
          rw [Nat.succ_mul]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hi small)
        have eq := ih _ cover y
        rwa [sum_image (by intro i _ j _ h;dsimp at h;omega)] at eq
      | join l r hl hr =>
        rw [limit,max_le_iff] at small
        simp only [step,value,Pi.add_apply,sum_add_distrib,hl small.1,hr small.2,add_mul]
    simpa only [term,tpow_apply,Fin.prod_univ_succ,y] using h q le_rfl

lemma degree (z : X → K) (e : ℤ) {n : ℕ} {j : ℤ}
    (ht : (atom z e).term n j ≠ 0) : j = n*e := by
  contrapose! ht
  induction n generalizing j with
  | zero => simp at ht;ext;simp [term,ht]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    have h := ih (show j-e ≠ ↑n*e from by omega)
    ext x
    simp only [term,step,h,Pi.zero_apply,mul_zero]

variable [NumberField K] [Rows K] [Fintype X]

def Fits (t : LocalIndex K) (u : ℝ) : GradedSum K X → Prop
  | .atom a e => LocalBound t a (u + e)
  | .join l r => (∃ v, t = .inl v) ∧ Fits t u l ∧ Fits t u r

lemma norm {t : LocalIndex K} {u : ℝ} (ok : q.Fits t u) (n : ℕ) (j : ℤ) :
    LocalBound t (q.term n j) (n * u + j) := by
  induction n generalizing j with
  | zero =>
    by_cases h : j = 0
    · subst j
      have h0 : q.term 0 0 = tpow (0 : X → K) 0 := by ext; simp [term]
      simpa only [h0,Int.cast_zero,add_zero] using
        (LocalBound.zero (t:=t) (a:=u) (X:=X)).pow 0
    · simp only [show q.term 0 j = 0 from funext fun i => ite_eq_right h]
      exact .zero
  | succ n ih =>
    have h (r : GradedSum K X) (valid : r.Fits t u) :
        LocalBound t (fun x => step (q.term n) j x r) ((↑(n+1:ℕ):ℝ)*u + j) := by
      induction r with
      | atom a e =>
        let e' : (Fin (n+1) → X) ≃ X × (Fin n → X) :=
          { toFun x := (x 0,fun i => x i.succ)
            invFun y := Fin.cons y.1 y.2
            left_inv x := by funext i; cases i using Fin.cases <;> simp
            right_inv y := by ext <;> simp }
        have ok' : LocalBound t a (u + e) := valid
        have eq : u+(e:ℝ)+(n*u+((j-e:ℤ):ℝ)) = (↑(n+1:ℕ):ℝ)*u + j := by push_cast;ring
        exact ((ok'.prod (ih (j-e))).comap e').mono eq.le
      | join l r hl hr =>
        obtain ⟨⟨v,rfl⟩,hv,hw⟩ := valid
        exact fun i => (hl hv i).add (hr hw i)
    exact h q ok

end GradedSum
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
