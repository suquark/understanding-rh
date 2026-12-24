module
public import RH.Tensor.Cost.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite list of inputs with their prices before packing. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Finset
open scoped Classical Pointwise
namespace FiniteStock.Direct
variable {K S : Type} [Field K]

structure Tariff (K S : Type) [Field K] where
  I : Type 1
  finite : Fintype I
  B : I → Obj K S
  cost : I → ℝ

attribute [instance] Tariff.finite

def stock (d : Tariff K S) (a : ℝ) : Set (Obj K S) :=
  {x | ∃ n : d.I → ℕ, (∑ i, (n i : ℝ) * d.cost i) ≤ a ∧ x = ∏ i, d.B i ^ n i}

def Affordable (d : Tariff K S) (x : Obj K S) (a : ℝ) : Prop :=
  CertifiedOrder {x} (stock d a)

variable {d : Tariff K S} {a b : ℝ} {x y : Obj K S}

theorem many {U V W : Set (Obj K S)} (h : ∀ y ∈ U, CertifiedOrder {y} V)
    (p : CertifiedOrder W U) : CertifiedOrder W V :=
  p.trans (fun T _ _ f y hy => h y hy T f y rfl)

theorem both {U V W Z : Set (Obj K S)} (h : CertifiedOrder U V)
    (k : CertifiedOrder W Z) : CertifiedOrder (U * W) (V * Z) := by
  apply (h.mul_right W).trans
  rw [mul_comm V W, mul_comm V Z]
  exact k.mul_right V

lemma combine {V W : Set (Obj K S)}
    (h : CertifiedOrder {x} V) (k : CertifiedOrder {y} W) :
    CertifiedOrder {x*y} (V*W) := by
  rw [← Set.singleton_mul_singleton]
  exact both h k

lemma affordable_mem (h : x ∈ stock d a) : Affordable d x a :=
  CertifiedOrder.of_sub (Set.singleton_subset_iff.mpr h)

lemma Affordable.through {V : Set (Obj K S)}
    (e : CertifiedOrder {x} V) (all : ∀ y ∈ V, Affordable d y a) :
    Affordable d x a := many all e

lemma Affordable.mono (h : Affordable d x a) (le : a ≤ b) : Affordable d x b := by
  apply CertifiedOrder.trans h
  apply CertifiedOrder.of_sub
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨n,hn.trans le,rfl⟩

lemma Affordable.change (h : Affordable d x a) (r : x.Res y) : Affordable d y a :=
  CertifiedOrder.trans (Dominated.tx (by rintro _ rfl; exact ⟨x,rfl,r⟩)) h

theorem stock_mul (d : Tariff K S) (a b : ℝ) :
    stock d a * stock d b ⊆ stock d (a+b) := by
  rintro _ ⟨_,⟨n,hn,rfl⟩,_,⟨m,hm,rfl⟩,rfl⟩
  refine ⟨fun i => n i + m i,?_,?_⟩
  · simp only [Nat.cast_add,add_mul,sum_add_distrib]
    exact add_le_add hn hm
  · simp only [pow_add,prod_mul_distrib]

lemma Affordable.mul (h : Affordable d x a) (k : Affordable d y b) :
    Affordable d (x*y) (a+b) :=
  (combine h k).trans (CertifiedOrder.of_sub (stock_mul d a b))

lemma Affordable.one (d : Tariff K S) : Affordable d 1 0 :=
  affordable_mem ⟨fun _ => 0, by simp, by simp⟩

lemma Affordable.input (d : Tariff K S) (i : d.I) : Affordable d (d.B i) (d.cost i) := by
  apply affordable_mem
  refine ⟨fun j => if j=i then 1 else 0,?_,?_⟩
  · simp [ite_mul]
  · rw [prod_eq_single i] <;> simp_all

lemma Affordable.pow (h : Affordable d x a) (n : ℕ) : Affordable d (x^n) (n*a) := by
  induction n with
  | zero => simpa using Affordable.one d
  | succ n ih => simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h

end FiniteStock.Direct
end
