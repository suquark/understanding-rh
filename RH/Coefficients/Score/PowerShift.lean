module
public import RH.Coefficients.Score.PowerProjection
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Shift identities for the integer projection, with explicit inverse. -/
@[expose] public noncomputable section
namespace PowerProjection
open Finset
variable {R : Type*} [CommRing R] {p n j : ℕ}

def conv (a b : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n+1), a i * (b (n-i)*↑(n.choose i))

private lemma assoc (a b c : ℕ → R) (n : ℕ) :
    conv a (conv b c) n = conv (conv a b) c n := by
  simp only [conv,mul_sum,sum_mul]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => (⟨x.1+x.2,x.1⟩:Σ _:ℕ,ℕ))
    (fun x _ => ⟨x.2,x.1-x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_range] at *
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_range] at *
    omega
  · intro x _
    simp
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_range] at h
    simp [Nat.add_sub_of_le (by omega : j ≤ i)]
  · rintro ⟨i,j⟩ h
    dsimp only
    have e := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n:=n) (Nat.le_add_right i j))
    rw [Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_mul] at e
    rw [Nat.sub_sub,Nat.add_sub_cancel_left]
    linear_combination -a i * b j * c (n-(i+j)) * e

private lemma const_left (b : ℕ → R) (n : ℕ) :
    conv (fun j => if j=0 then 1 else 0) b n=b n := by
  simp [conv]

def signed (p j : ℕ) : ℤ := if p ∣ j then (-1:ℤ)^j else 0

/-- Inverse of the signed binomial shift. The nonzero terms retain step p. -/
def undo (p : ℕ) (n : ℕ) : ℤ :=
  if n=0 then 1 else -∑ i ∈ (range n).attach,
    undo p i * (signed p (n-i) * (n.choose i:ℤ))
termination_by n
decreasing_by exact mem_range.mp i.property

private lemma signs (p n : ℕ) :
    conv (undo p) (signed p) n=if n=0 then 1 else 0 := by
  rw [conv,sum_range_succ]
  conv_lhs => rhs; lhs; rw [undo]
  simp only [tsub_self,signed,dvd_zero,ite_true,pow_zero,Nat.choose_self,Nat.cast_one,
     mul_one,Finset.sum_attach (range n)
       (fun i => undo p i * ((if p ∣ n-i then (-1:ℤ)^(n-i) else 0)*(n.choose i:ℤ)))]
  by_cases h : n=0
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right h,add_neg_cancel]

private lemma outside (p n : ℕ) (h : ¬p ∣ n) : undo p n=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [undo,ite_eq_right (by rintro rfl; exact h (dvd_zero _))]
    rw [neg_eq_zero]
    apply sum_eq_zero
    intro i _
    have hi := mem_range.mp i.property
    by_cases hp : p ∣ i.val
    · have h' : ¬ p ∣ n-i.val := fun he => h (by
        simpa [Nat.add_sub_of_le hi.le] using dvd_add hp he)
      simp [signed,h']
    · rw [ih _ hi hp,zero_mul]

def raised (p : ℕ) (a : R) (v : ℕ → ℤ) (i : ℕ) : R := (v i:R)*a^(i/p)

private lemma factor_signed (p : ℕ) (a : R) : factor p a = raised p a (signed p) := by
  funext i
  by_cases h : p ∣ i <;> simp [h,factor,raised,signed]

private lemma rescind (hp : 0<p) (a : R) (n : ℕ) :
    conv (raised p a (undo p)) (factor p a) n = if n=0 then 1 else 0 := by
  have eq : conv (raised p a (undo p)) (factor p a) n =
      ((conv (undo p) (signed p) n : ℤ):R)*a^(n/p) := by
    rw [conv,factor_signed,conv,Int.cast_sum,sum_mul]
    apply sum_congr rfl
    intro i hi
    simp only [raised,Int.cast_mul,Int.cast_natCast]
    by_cases h : p ∣ i
    · have he : i/p + (n-i)/p=n/p := by
        obtain ⟨r,rfl⟩ := h
        rw [Nat.mul_div_cancel_left _ hp,←Nat.mul_add_div hp,
            Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
      rw [←he,pow_add]
      ring
    · rw [outside p i h,Int.cast_zero,zero_mul,zero_mul,zero_mul,zero_mul]
  rw [eq,signs]
  split
  · next h => simp [h]
  · simp

private lemma left_undo (hp : 0<p) (a : R) (x : ℕ → R) (n : ℕ) :
    conv (raised p a (undo p)) (conv (factor p a) x) n=x n := by
  rw [assoc,funext (rescind hp a),const_left]

private lemma to_block (hp : 0<p) (a : R) (v : ℕ → ℤ)
    (hv : ∀ i, ¬ p ∣ i → v i=0) (x : ℕ → R) (n : ℕ) :
    conv (raised p a v) x n =
      ∑ j ∈ range (n/p+1), a^j * ((v (p*j):R) * ↑(n.choose (p*j))) * x (n-p*j) := by
  rw [conv,←sum_filter_of_ne (fun i hi h => by
      by_contra hno; exact h (by simp [raised,hv i hno]) :
      ∀ i ∈ range (n+1), raised p a v i * (x (n-i) * ↑(n.choose i)) ≠ 0 → p ∣ i)]
  symm
  refine sum_bij' (fun j _ => p*j) (fun i _ => i/p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by
      rw [mul_comm,←Nat.le_div_iff_mul_le hp]
      exact Nat.le_of_lt_succ (mem_range.mp hj))),dvd_mul_right ..⟩
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))))
  · intro j _
    exact Nat.mul_div_cancel_left j hp
  · intro i hi
    exact Nat.mul_div_cancel' (mem_filter.mp hi).2
  · intro j _
    rw [raised,Nat.mul_div_cancel_left _ hp]
    ring

private lemma read_conv (p n : ℕ) (x a b : R) :
    read p n x a b=conv (factor p b) (conv (factor p a) (fun d => x^d)) n := by
  simp only [read,conv,mul_assoc]

private lemma factor_zero (hp : 0<p) :
    factor p (0:R) = fun i => if i=0 then 1 else 0 := by
  funext i
  by_cases hi : i=0
  · simp [hi,factor]
  rw [ite_eq_right hi,factor]
  split
  · next h =>
    obtain ⟨r,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hp,zero_pow (by rintro rfl; simp at hi),mul_zero]
  · rfl

/-- The row index r contributes its own sign, in addition to the signs in read. -/
def J (p n r : ℕ) (x : R) (f : R × R) :=
  if r ≤ n then (-1:R)^r * ↑(n.choose r) * read p (n-r) x f.1 f.2 else 0

def move (p : ℕ) (f g : R × R) (a : R) (v : ℕ → ℤ) (x : R) :=
  (∀ i, ¬ p ∣ i → v i = 0) ∧
  ∀ n, read p n x g.1 g.2 =
    conv (raised p a v) (fun d => read p d x f.1 f.2) n

theorem J_zero (hp : 0<p) (n r : ℕ) (x : R) :
    J p n r x 0 = if r ≤ n then (-1:R)^r * ↑(n.choose r) * x^(n-r) else 0 := by
  simp only [J,read_conv,Prod.fst_zero,Prod.snd_zero,factor_zero hp,const_left]

private lemma two_way (hp : 0<p) (x a : R) (f g : R × R)
    (h : ∀ n, read p n x g.1 g.2 =
      conv (factor p a) (fun d => read p d x f.1 f.2) n) :
    move p f g a (signed p) x ∧ move p g f a (undo p) x := by
  refine ⟨⟨fun i hi => by simp [signed,hi],?_⟩,⟨outside p,?_⟩⟩
  · intro n
    rw [h,←factor_signed]
  · intro n
    simp only [h,left_undo hp]

theorem power_both (hp : 0<p) (x a : R) :
    move p 0 (a,0) a (signed p) x ∧ move p (a,0) 0 a (undo p) x := by
  apply two_way hp
  simp only [read_conv,Prod.fst_zero,Prod.snd_zero,factor_zero hp,const_left]
  intro n; trivial

theorem row_both (hp : 0<p) (x a b : R) :
    move p (a,0) (a,b) b (signed p) x ∧ move p (a,b) (a,0) b (undo p) x := by
  apply two_way hp
  simp only [read_conv,factor_zero hp,const_left]
  intro n; trivial

private lemma summands (hp : 0<p) (n r : ℕ) {x a : R} {f g : R × R} {v : ℕ → ℤ}
    (h : move p f g a v x) :
    J p n r x g = ∑ j ∈ range (n/p+1),
      if r+p*j ≤ n then
        (-1:R)^r * ↑(n.choose r) * (a^j * ((v (p*j):R) * ↑((n-r).choose (p*j))) *
          read p (n-r-p*j) x f.1 f.2) else 0 := by
  rw [J]
  by_cases hr : r ≤ n
  · rw [ite_eq_left hr,h.2,to_block hp _ _ h.1,mul_sum]
    symm
    refine (sum_subset (s₁:=range ((n-r)/p+1)) (s₂:=range (n/p+1))
      (range_mono (Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _)))) ?_).symm.trans ?_
    · intro j hj hj'
      simp only [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hp] at hj'
      rw [mul_comm p]
      rw [ite_eq_right (by omega)]
    · apply sum_congr rfl
      intro i hi
      simp only [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hp] at hi
      rw [ite_eq_left (by rw [mul_comm p]; omega)]
  · rw [ite_eq_right hr]
    exact (sum_eq_zero (fun j _ => ite_eq_right (by omega))).symm

private lemma bin_power (n r d : ℕ) :
    n.choose r * (n-r).choose d = n.choose d * (n-d).choose r := by
  have e1 := Nat.choose_mul (n:=n) (Nat.le_add_right r d)
  have e2 := Nat.choose_mul (n:=n) (Nat.le_add_left d r)
  rw [Nat.add_sub_cancel_left] at e1
  rw [Nat.add_sub_cancel_right] at e2
  rw [←e1,←e2,← Nat.choose_symm (Nat.le_add_right r d),Nat.add_sub_cancel_left]

def coeff (p : ℕ) (v : ℕ → ℤ) (n j : ℕ) : ℤ := v (p*j) * ↑(n.choose (p*j))

theorem power_eq (hp : 0<p) (n r : ℕ) {x a : R} {f g : R × R} {v : ℕ → ℤ}
    (h : move p f g a v x) :
    J p n r x g = ∑ j ∈ range (n/p+1),
      (coeff p v n j:R) * a^j * J p (n-p*j) r x f := by
  rw [summands hp n r h]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hp] at hi
  rw [mul_comm] at hi
  rw [J]
  by_cases he : r+p*i ≤ n
  · have e := congrArg (Nat.cast : ℕ → R) (bin_power n r (p*i))
    rw [Nat.cast_mul,Nat.cast_mul] at e
    rw [ite_eq_left he,ite_eq_left (by omega),coeff,Int.cast_mul,Int.cast_natCast,
       show n-r-p*i=n-p*i-r by omega]
    linear_combination (-1:R)^r * a^i * (v (p*i):R) * read p (n-p*i-r) x f.1 f.2 * e
  · rw [ite_eq_right he,ite_eq_right (by omega),mul_zero]

def rowcoeff (p : ℕ) (v : ℕ → ℤ) (r j : ℕ) : ℤ :=
  (-1:ℤ)^(p*j) * coeff p v (r+p*j) j

theorem row_eq (hp : 0<p) (n r : ℕ) {x a : R} {f g : R × R} {v : ℕ → ℤ}
    (h : move p f g a v x) :
    J p n r x g = ∑ j ∈ range (n/p+1),
      (rowcoeff p v r j:R) * a^j * J p n (r+p*j) x f := by
  rw [summands hp n r h]
  apply sum_congr rfl
  intro i hi
  rw [J]
  by_cases he : r+p*i ≤ n
  · have e := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n:=n) (Nat.le_add_right r (p*i)))
    rw [Nat.add_sub_cancel_left,←Nat.choose_symm (Nat.le_add_right r (p*i)),Nat.add_sub_cancel_left,
      Nat.cast_mul,Nat.cast_mul] at e
    rw [ite_eq_left he,ite_eq_left he,rowcoeff,coeff,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast,Int.cast_pow,Int.cast_neg,Int.cast_one,Nat.sub_sub,pow_add]
    have one : (-1:R)^(p*i)*(-1)^(p*i)=1 := by rw [←mul_pow];simp
    generalize read p (n-(r+p*i)) x f.1 f.2 = C
    linear_combination -(-1:R)^r * a^i * (v (p*i):R) * C * e -
       (-1:R)^r * a^i * (v (p*i):R) * C * ↑(n.choose (r+p*i)) * ↑((r+p*i).choose (p*i)) * one
  · rw [ite_eq_right he,ite_eq_right he,mul_zero]

end PowerProjection
end
