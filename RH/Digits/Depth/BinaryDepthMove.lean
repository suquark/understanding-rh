import RH.Digits.Depth.BinaryDepth

/-!
A permutation depending on the central assignment acts on every
formal signal, not only on coefficients. Its entries are orthogonal
idempotents from the genuine signal algebra.
-/

namespace UniformDigits.BinaryDepth
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Probes
open BinarySquare Finset
noncomputable section

variable {E : Type} {n : ℕ} {V : View Plane E}

abbrev Word (E : Type) (n : ℕ) := E → Fin n → ZMod 2
abbrev Perm (E : Type) (n : ℕ) := E → Equiv.Perm (Fin n)

def permuted (π : Perm E n) (x : Word E n) : Word E n :=
  fun e i => x e ((π e).symm i)

def inv (π : Perm E n) : Perm E n := fun e => (π e).symm

def entry (π : Perm E n) (i j : Fin n) : E → ZMod 2 :=
  fun e => if (π e).symm i = j then 1 else 0

variable (D : Depth 2 E) (π : Perm E n)

def act (x : Fin n → D.A) (i : Fin n) := ∑ j, D.ι (entry π i j)*x j

theorem act_actual (x : Word E n) (i : Fin n) :
    act D π (fun j => D.ι (fun e => x e j)) i = D.ι (fun e => permuted π x e i) := by
  unfold act
  simp_rw [← map_mul, ← map_sum]
  congr 1
  funext e
  simp [Finset.sum_apply,entry,permuted]

private theorem select (x : Fin n → D.A) (i j : Fin n) :
    D.ι (entry π i j)*act D π x i = D.ι (entry π i j)*x j := by
  rw [act, mul_sum, sum_eq_single j]
  · have sq : entry π i j * entry π i j = entry π i j := by
      funext e
      simp [entry]
    rw [← mul_assoc, ← map_mul, sq]
  · intro k _ h
    have disjoint : entry π i j * entry π i k = 0 := by
      funext e
      simp [entry]
      intro a b
      exact h (a.symm.trans b)
    rw [← mul_assoc, ← map_mul, disjoint, map_zero, zero_mul]
  · simp

def operator : (Fin n → D.A) →+* (Fin n → D.A) where
  toFun := act D π
  map_one' := by
    funext i
    have e : D.ι (fun _ => 1) = 1 := map_one D.ι
    simpa [permuted,e] using! act_actual D π (fun _ _ => 1) i
  map_zero' := by funext i; simp [act]
  map_add' := by intros; funext i; simp [act,mul_add,sum_add_distrib]
  map_mul' x y := by
    funext i
    change (∑ j, D.ι (entry π i j)*(x j*y j)) =
      (∑ j, D.ι (entry π i j)*x j)*act D π y i
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro j _
    rw [mul_right_comm _ (x j), select, mul_assoc, mul_comm (y j)]

theorem undo (x : Fin n → D.A) : operator D π (operator D (inv π) x) = x := by
  funext i
  change (∑ j, D.ι (entry π i j) * ∑ k, D.ι (entry (inv π) j k) * x k) = x i
  simp_rw [mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm]
  simp_rw [← sum_mul, ← map_sum]
  have e (k : Fin n) : (∑ j, entry π i j * entry (inv π) j k) = if i = k then 1 else 0 := by
    funext a
    rw [Finset.sum_apply, sum_eq_single ((π a).symm i)]
    · by_cases h : i = k <;> simp [entry, inv, h]
    · intro j _ hj
      simp [entry,Ne.symm hj]
    · simp
  simp [e, apply_ite]

variable {p : BinarySquare.Profile} {γ : ℝ} {hγ : 0 ≤ γ} {π} {D}

/-- One controller cell is used for both matrices. Its support
dominates the three projections of S. -/
structure Control (p : BinarySquare.Profile) (V : View Plane E) (π : Perm E n) where
  K : Cell
  holds : V.center.HoldsOn K π
  support : ∀ P, p.support P ≤ K.support (vec P)

def Control.reverse (a : Control p V π) : Control p V (inv π) :=
  ⟨a.K, a.holds.map Equiv.symm, a.support⟩

def movement (a : Control p V π) (s : D.Supports V) (h₁ : γ ≤ 1) :
    Movement (rules D hγ) p (Fin n) where
  perm := operator D π
  entry := fun i j => D.ι (entry π i j)
  matrix := fun _ _ => rfl
  held := by
    intro i j
    have h : V.center.HoldsOn a.K (entry π i j) :=
      a.holds.map (fun r => if r.symm i = j then 1 else 0)
    exact (rules D hγ).weaken (held s h h₁) a.support

end
end UniformDigits.BinaryDepth
