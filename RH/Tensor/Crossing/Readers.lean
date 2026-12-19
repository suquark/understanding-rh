module

public import RH.Tensor.Crossing.Rows

/-! When z = 1 every nonconstant correcting term has degree at least N+1.
It cannot affect an entry of the specified degree. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset MvPolynomial
variable {N : ℕ}
variable {S : Type} [CommRing S]

namespace Crossing
noncomputable def unitOn {ι : Type} (a : Fin N → ι) : MvPolynomial ι S :=
  (∏ i, (1-X (a i)^(N+1))) ^ N
noncomputable def unary (N : ℕ) : MvPolynomial (Fin N) S := (unitOn (id : Fin N → Fin N))^2
end Crossing

namespace Direct

def diag {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι →₀ ℕ) :
    Finset ((ι →₀ ℕ) × (ι →₀ ℕ)) :=
  (univ : Finset (∀ i, Fin (a i + 1))).image (fun b =>
    (pack fun i => (b i).val, pack fun i => a i - (b i).val))

lemma diag_eq {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι →₀ ℕ) : diag a = antidiagonal a := by
  ext ⟨x,y⟩
  rw [diag,mem_image,mem_antidiagonal]
  constructor
  · rintro ⟨b,_,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    ext i
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (b i).isLt)
  · rintro rfl
    refine ⟨fun i => ⟨x i,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩,mem_univ _,?_⟩
    apply Prod.ext
    · ext i
      rfl
    · ext i
      exact Nat.add_sub_cancel_left _ _


private lemma discard {H : ℕ} {L : Reader (Fin N)} (h : H ≤ N) (b : bounded H L)
    (p : MvPolynomial (Fin N) S) : read L (p * Crossing.unary N) = read L p := by
  have one (j : Fin N) (q : MvPolynomial (Fin N) S) :
      read L (q * (1-X j^(N+1))) = read L q := by
    unfold read Finsupp.sum
    refine sum_congr rfl fun a ha => ?_
    have no : ¬ Finsupp.single j (N+1) ≤ a := by
      intro e
      have := Finsupp.degree_mono e
      rw [Finsupp.degree_single] at this
      exact (Nat.not_succ_le_self N) (this.trans ((b _ ha).trans h))
    dsimp only
    rw [mul_sub,mul_one,coeff_sub,X_pow_eq_monomial,coeff_mul_monomial',ite_eq_right no,sub_zero]
  have many (q : MvPolynomial (Fin N) S) :
      read L (q * ∏ j, (1-X j^(N+1))) = read L q := by
    induction (univ : Finset (Fin N)) using Finset.induction_on generalizing q with
    | empty => simp
    | insert j s e ih => rw [prod_insert e,← mul_assoc,ih,one]
  unfold Crossing.unary Crossing.unitOn
  simp only [id_eq,← pow_mul]
  induction (N*2) with
  | zero => simp
  | succ n ih => rw [pow_succ,← mul_assoc,many,ih]

end Direct
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

/-! At z=1 the correction starts above every requested exponent. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset MvPolynomial
variable {N : ℕ}

private lemma nested (P : Rows N) (L R : Reader (Fin N)) :
    L.sum (fun a ca => R.sum (fun b cb => ca * cb * (P.coeff a).coeff b)) =
      read R (read L P) := by
  simp only [read,Finsupp.sum,coeff_sum,coeff_smul,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp only [zsmul_eq_mul,Int.cast_id]
  ac_rfl

private lemma read_C (P : Rows N) (L : Reader (Fin N)) (U : MvPolynomial (Fin N) ℤ) :
    read L (P*C U) = read L P * U := by
  rw [mul_comm _ (C U)]
  simp only [read,Finsupp.sum,coeff_C_mul,sum_mul,zsmul_eq_mul]
  exact sum_congr rfl fun i _ => by ac_rfl

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Direct
open MvPolynomial

theorem pair_weighted {H N : ℕ} (h : H ≤ N) :
    (∀ i a, a ∈ (left N H i).support → a.degree ≤ H) ∧
    (∀ j b, b ∈ (right N H j).support → b.degree ≤ H) ∧
    ∀ i j, (left N H i).sum (fun a ca => (right N H j).sum
      (fun b cb => ca * cb * ((kernel N * Crossing.unary N * C (Crossing.unary N)).coeff a).coeff b)) =
        if i = j then 1 else 0 := by
  obtain ⟨hl,hr,e⟩ := pair h
  refine ⟨hl,hr,fun i j => ?_⟩
  rw [nested, ← e i j,read_C,discard h (hl i),discard h (hr j)]

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions.Direct

/-! Apply a bounded reader in each of four independent variables.
The second product has its factors in reverse order. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset MvPolynomial

namespace Pairing

private lemma four_sum {α I : Type} [Fintype I] (A B X Y : Finset α)
    (f : α → α → α → α → I → ℤ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ x ∈ X, ∑ y ∈ Y, ∑ i, f a b x y i) =
    ∑ i, ∑ a ∈ A, ∑ b ∈ B, ∑ x ∈ X, ∑ y ∈ Y, f a b x y i := by
  symm
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

private lemma factor {α : Type} (A B X Y : Finset α) (f g : α → α → ℤ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ x ∈ X, ∑ y ∈ Y, f a x * g b y) =
    (∑ a ∈ A, ∑ x ∈ X, f a x) * (∑ b ∈ B, ∑ y ∈ Y, g b y) := by
  simp only [sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_comm

def leg {α I : Type} (A X : α →₀ ℤ) (f : α → α → I → ℤ) (i : I) : ℤ :=
  ∑ a ∈ A.support, ∑ x ∈ X.support, A a * X x * f a x i

private lemma apply_four {α I J : Type} [Fintype I] [Fintype J]
    (A B X Y : α →₀ ℤ) (Q : α → α → ℤ)
    (f g : α → α → I → ℤ) (f' g' : α → α → J → ℤ)
    (law : ∀ a ∈ A.support, ∀ x ∈ X.support, ∀ b ∈ B.support, ∀ y ∈ Y.support,
      Q a b * Q x y = (∑ i, f a x i * g b y i) + ∑ j, f' a y j * g' b x j) :
    (A.sum fun a ca => B.sum fun b cb => ca * cb * Q a b) *
    (X.sum fun x cx => Y.sum fun y cy => cx * cy * Q x y) =
    (∑ i, leg A X f i * leg B Y g i) + ∑ j, leg B X g' j * leg A Y f' j := by
  let U := fun a b x y i => (A a * X x * f a x i) * (B b * Y y * g b y i)
  let W := fun a b x y j => (B b * X x * g' b x j) * (A a * Y y * f' a y j)
  trans ∑ a ∈ A.support, ∑ b ∈ B.support, ∑ x ∈ X.support, ∑ y ∈ Y.support,
    ((∑ i, U a b x y i) + ∑ j, W a b x y j)
  · simp only [Finsupp.sum,sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb =>
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    trans (A a * B b * (X x * Y y)) * (Q a b * Q x y)
    · ac_rfl
    rw [law a ha x hx b hb y hy,mul_add,mul_sum,mul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun j _ => ?_)
    · unfold U
      ac_rfl
    · unfold W
      ac_rfl
  simp only [sum_add_distrib]
  rw [four_sum _ _ _ _ U,four_sum _ _ _ _ W]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun j _ => ?_)
  · exact factor _ _ _ _ (fun a x => A a * X x * f a x i) (fun b y => B b * Y y * g b y i)
  · rw [sum_comm]
    exact factor _ _ _ _ (fun b x => B b * X x * g' b x j) (fun a y => A a * Y y * f' a y j)

end Pairing
open Pairing

theorem on_legs {N H E : ℕ} (hH : H ≤ N) (hE : E ≤ N)
    {I J : Type} [Fintype I] [Fintype J]
    (f g : Exp N → Exp N → I → ℤ) (f' g' : Exp N → Exp N → J → ℤ)
    (law : let K := kernel N * Crossing.unary N * C (Crossing.unary N)
           let Q := fun a b => (K.coeff a).coeff b
           ∀ a x b y : Exp N, a.degree ≤ E → x.degree ≤ H → b.degree ≤ E → y.degree ≤ H →
             Q a b * Q x y = (∑ i, f a x i * g b y i) + ∑ j, f' a y j * g' b x j) :
    let L := Direct.left N H
    let R := Direct.right N H
    let A := Direct.left N E
    let B := Direct.right N E
    ∀ x y a b, (if x = y then 1 else 0) * (if a = b then 1 else 0) =
      (∑ i, leg (A a) (L x) f i * leg (B b) (R y) g i) +
        ∑ j, leg (B b) (L x) g' j * leg (A a) (R y) f' j := by
  intro L R A B
  have hs := Direct.pair_weighted hH
  have es := Direct.pair_weighted hE
  obtain ⟨hl,hr,lr⟩ := hs
  obtain ⟨ha,hb,ab⟩ := es
  intro x y a b
  rw [← lr x y,← ab a b,mul_comm]
  exact apply_four _ _ _ _ _ f g f' g' fun u hu v hv w hw t ht =>
    law u v w t (ha a u hu) (hl x v hv) (hb b w hw) (hr y t ht)

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end
