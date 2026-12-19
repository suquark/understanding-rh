module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import Mathlib.Topology.Order.LiminfLimsup
public import RH.Tensor.Layout.Separation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public noncomputable section
namespace Radial.Peak
open scoped Classical
variable {M : Type*} [CommMonoid M]
    (s : Finset M) (a : M → ℕ) (h : ℝ) (L : M → ℝ)

/-- Perturbing the multiplicity at one tensor changes the quadratic
penalty by the displayed slope and one unit of curvature. -/
def word := ∏ i ∈ s, i ^ a i
def fee := ∑ i ∈ s, (h * (a i : ℝ)^2 - L i * a i)
def slope (i : M) := 2*h*(a i : ℝ) - L i
def push (i : M) := Function.update a i (a i+1)
def pop (i : M) := Function.update a i (a i-1)

lemma push_word {i : M} (hi : i ∈ s) : word s (push a i) = word s a * i := by
  unfold word
  rw [← s.prod_erase_mul _ hi, ← s.prod_erase_mul (fun y => y ^ a y) hi]
  have e : (∏ y ∈ s.erase i, y ^ push a i y) = ∏ y ∈ s.erase i, y ^ a y :=
    Finset.prod_congr rfl fun y hy => by rw [push,Function.update_of_ne (Finset.mem_erase.mp hy).1]
  rw [e, push, Function.update_self, pow_succ, mul_assoc]

omit [CommMonoid M] in
lemma push_pop {i : M} (p : 0 < a i) : push (pop a i) i = a := by
  simp only [push,pop,Function.update_self,Nat.sub_add_cancel (Nat.one_le_of_lt p),
    Function.update_idem,Function.update_eq_self]

omit [CommMonoid M] in
lemma fee_push {i : M} (hi : i ∈ s) :
    fee s (push a i) h L = fee s a h L + slope a h L i + h := by
  let c := fun b : M → ℕ => fun j => h * (b j:ℝ)^2 - L j * b j
  have e : (∑ y ∈ s.erase i, c (push a i) y) = ∑ y ∈ s.erase i, c a y :=
    Finset.sum_congr rfl fun y hy => by
      unfold c push
      rw [Function.update_of_ne (Finset.mem_erase.mp hy).1]
  change (∑ y ∈ s, c (push a i) y) = (∑ y ∈ s, c a y) + _ + _
  rw [← s.add_sum_erase _ hi,← s.add_sum_erase (c a) hi,e]
  simp only [c,push,Function.update_self,slope,Nat.cast_succ]
  ring

omit [CommMonoid M] in
lemma fee_pop {i : M} (hi : i ∈ s) (p : 0 < a i) :
    fee s (pop a i) h L = fee s a h L - slope a h L i + h := by
  have t := fee_push s (pop a i) h L hi
  rw [push_pop _ p,slope,pop,Function.update_self,Nat.cast_pred p] at t
  unfold slope pop
  linarith only [t]

omit [CommMonoid M] in
lemma slope_push (hp : 0 < h) (i j : M) :
    slope a h L j ≤ slope (push a i) h L j ∧ slope (push a i) h L j ≤ slope a h L j + 2*h := by
  by_cases e : j = i
  · subst j
    simp only [slope,push,Function.update_self,Nat.cast_succ]
    constructor <;> linarith
  simp only [slope,push,Function.update_of_ne e]
  constructor <;> linarith

/-- Descend in fixed size steps. Both the start and the number of steps
can be bounded before making any comparisons. -/
lemma descend (P : ℝ → Prop) (a b j : ℝ) (hj : 0 < j)
    (start : ∀ t, a ≤ t → P t)
    (next : ∀ t, b ≤ t → P (t+j) → P t) : P b := by
  let n := ⌈(a-b)/j⌉₊
  have enough : a ≤ b + n*j := by
    have g := (div_le_iff₀ hj).mp (show (a-b)/j ≤ (n:ℝ) from Nat.le_ceil _)
    linarith
  have go (k : ℕ) : P (b+k*j) → P b := by
    induction k with
    | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using (id : P b → P b)
    | succ k ih =>
      intro g
      apply ih
      apply next _ (le_add_of_nonneg_right (by positivity))
      rwa [Nat.cast_succ,add_mul,one_mul,← add_assoc] at g
  exact go n (start _ enough)

end Radial.Peak
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open scoped Classical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A] {R : A → A → Prop}

/-- A budget quotation is inherited by cheaper objects. -/
structure Budget (R : A → A → Prop) (D : A → ℝ → Prop) : Prop where
  one : D 1 0
  mono {x y b} : R x y → D y b → D x b
  mul {x y a b} : D x a → D y b → D (x*y) (a+b)
  sup {x y a b} : D x a → D y b → D (x ⊔ y) (max a b)

/-- Products use a single cost bound, including the empty product. -/
lemma Budget.prod {D : A → ℝ → Prop} (hd : Budget R D)
    {ι : Type*} {s : Finset ι} {f : ι → A} {b : ι → ℝ}
    (h : ∀ i ∈ s, D (f i) (b i)) : D (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hd.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hd.mul (h _ (Finset.mem_insert_self ..)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

namespace Units
open Radial.Peak

variable {s : Finset A} {lo hi : A → ℕ}

/-- The two ends of every integer interval are known before testing the row. -/
structure Row (s : Finset A) (lo hi : A → ℕ) (E : A → Finset A → Prop) (a : A → ℕ) : Prop where
  low : ∀ i ∈ s, lo i ≤ a i
  cap : ∀ i ∈ s, a i ≤ hi i
  anywhere : ∀ i ∈ s, ∀ (t : Finset A), t ⊆ s → E i t → ∃ j ∈ t, a i ≤ a j + 1
  mul : ∀ i ∈ s, ∀ j ∈ s, i*j ∈ s →
    a (i*j) ≤ a i + a j + 2 ∧ a i + a j ≤ a (i*j) + 2

def energy (s : Finset A) (a : A → ℕ) := ∑ i ∈ s, a i ^ 2

omit [CommMonoid A] [SemilatticeSup A] in
lemma up (a : A → ℕ) {i : A} (h : i ∈ s) :
    energy s (push a i) = energy s a + 2*a i + 1 := by
  have e := fee_push s a 1 (fun _ => 0) h
  simp only [fee, Radial.Peak.slope, one_mul, zero_mul, sub_zero] at e
  unfold energy
  exact_mod_cast e

omit [CommMonoid A] [SemilatticeSup A] in
lemma down (a : A → ℕ) {i : A} (h : i ∈ s) :
    energy s (pop a i) + 2*a i ≤ energy s a + 1 := by
  by_cases p : 0 < a i
  · have e := up (pop a i) h
    rw [push_pop a p] at e
    simp only [pop, Function.update_self] at e ⊢
    omega
  · have eq : pop a i = a := by
      rw [pop, show a i - 1 = a i by omega, Function.update_eq_self]
    rw [eq]; omega

lemma remove (hr : Compatible R) (a : A → ℕ) {i : A} (h : i ∈ s) :
    R (word s a) (word s (pop a i)*i) := by
  by_cases p : 0 < a i
  · rw [← push_word _ _ h, push_pop a p]; exact hr.refl _
  · rw [pop, show a i - 1 = a i by omega, Function.update_eq_self]
    exact hr.le_mul_right _ _

omit [CommMonoid A] [SemilatticeSup A] in
lemma higher (a : A → ℕ) (i j : A) : push a i j ≤ a j + 1 := by
  by_cases e : j = i
  · subst j; simp [push]
  · simp [push,Function.update_of_ne e]

omit [CommMonoid A] [SemilatticeSup A] in
lemma lower (a : A → ℕ) (i j : A) : pop a i j ≤ a j ∧ a j ≤ pop a i j + 1 := by
  by_cases e : j = i
  · subst j; simp [pop]; omega
  · simp [pop,Function.update_of_ne e]

variable {C : A} {w : ℝ} {D : A → ℝ → Prop} {E : A → Finset A → Prop}

/-- Once no more reference products remain, the upper bounds pay for the whole word. -/
lemma finish (hd : Budget R D) (top : ∀ i ∈ s, ∃ b, D i b ∧ b ≤ 2 * hi i) (a : A → ℕ) :
    ∃ b, D (word s a) b ∧ b ≤ (energy s a : ℝ) + energy s hi := by
  choose! cost pay small using top
  have power (i : A) (h : i ∈ s) (n : ℕ) : D (i^n) (n * cost i) := by
    induction n with
    | zero => simpa using hd.one
    | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact hd.mul ih (pay i h)
  refine ⟨_,hd.prod (b := fun i => a i * cost i) (fun i e => power i e _),?_⟩
  simp only [energy,Nat.cast_sum,Nat.cast_pow,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i h
  exact (mul_le_mul_of_nonneg_left (small i h) (Nat.cast_nonneg _)).trans
    (by nlinarith only [sq_nonneg ((a i : ℝ) - hi i)])

/-- If every integer row fails, a failed comparison gives a swap into a
smaller integer square sum. The same comparisons are used throughout. -/
lemma settle [SupDistrib A] (hr : Compatible R) (hd : Budget R D)
    (top : ∀ i ∈ s, ∃ b, D i b ∧ b ≤ 2 * hi i)
    (draw : ∀ i ∈ s, 0 < lo i → ∃ u b, R C (i*u) ∧ D u b ∧ b + 2 * lo i ≤ w)
    (he : ∀ i ∈ s, ∀ t : Finset A, t ⊆ s → E i t → ∃ ht : t.Nonempty, R i (t.sup' ht id))
    (stop : ∀ a, Row s lo hi E a → False) (k : ℕ) (a : A → ℕ) :
    ∃ b, D (C^k * word s a) b ∧ b + k ≤ w*k + (energy s a : ℝ) + energy s hi := by
  induction k generalizing a with
  | zero => simpa using finish hd top a
  | succ k previous =>
    induction hn : energy s a using Nat.strong_induction_on generalizing a with
    | h n ih =>
    let ok (z : A) := ∃ b, D (C^(k+1) * z) b ∧ b + (↑(k+1 : ℕ) : ℝ) ≤ w*↑(k+1 : ℕ) + n + energy s hi
    have next (z : A → ℕ) (sm : energy s z < energy s a) : ok (word s z) := by
      obtain ⟨j,g,f⟩ := ih _ (sm.trans_eq hn) z rfl
      exact ⟨j,g, f.trans (by gcongr; omega)⟩
    have back {u v : A} (r : R u v) (p : ok v) : ok u := by
      obtain ⟨j,g,f⟩ := p
      exact ⟨j,hd.mono (hr.mul_left _ r) g,f⟩
    change ok (word s a)
    by_contra bad
    apply stop a
    constructor
    · intro i hi'
      by_contra! small
      obtain ⟨u,d,r,f,cost⟩ := draw i hi' (by omega)
      obtain ⟨j,p,g⟩ := previous (push a i)
      rw [up a hi'] at g
      rw [push_word _ _ hi'] at p
      apply bad
      refine ⟨j+d,hd.mono ?_ (hd.mul p f),?_⟩
      · rw [pow_succ]
        convert hr.mul_right (word s a) (hr.mul_left (C^k) r) using 1
        ac_rfl
      · have lt : (a i:ℝ)+1 ≤ lo i := by exact_mod_cast small
        rw [← hn]
        push_cast at *
        linarith only [lt,g,cost]
    · intro i h
      by_contra! big
      have gain : energy s (pop a i) + 2*hi i < energy s a := by
        have := down a h
        omega
      obtain ⟨j,p,g⟩ := ih _ (show energy s (pop a i) < n by omega) (pop a i) rfl
      obtain ⟨d,f,cost⟩ := top i h
      apply bad
      apply back (remove hr a h)
      unfold ok
      rw [← mul_assoc]
      refine ⟨j+d,hd.mul p f,?_⟩
      have le : (energy s (pop a i) : ℝ) + 2*hi i ≤ n := by exact_mod_cast (gain.trans_eq hn).le
      linarith only [le,g,cost]
    · intro i h t ht hit
      by_contra! gap
      obtain ⟨ne,cover⟩ := he i h t ht hit
      apply bad
      apply back (remove hr a h)
      apply back (hr.mul_left _ cover)
      refine Finset.sup'_induction ne id (p:=fun j => ok (word s (pop a i) * j)) ?_ ?_
      · rintro u ⟨b,tb,hb⟩ v ⟨c,tc,hc⟩
        unfold ok
        rw [SupDistrib.mul_sup,SupDistrib.mul_sup]
        refine ⟨max b c,hd.sup tb tc,?_⟩
        rcases max_choice b c with e|e
        · rwa [e]
        · rwa [e]
      · intro j hj
        have mem := ht hj
        rw [id_eq,← push_word _ _ mem]
        apply next
        rw [up _ mem]
        have := down a h
        have := (lower a i j).1
        have := gap j hj
        omega
    · intro i hi j hj h
      constructor
      · by_contra! gap
        apply bad
        apply back (remove hr a h)
        rw [← mul_assoc,← push_word _ _ hi,← push_word _ _ hj]
        apply next
        rw [up _ hj,up _ hi]
        have d := down a h
        have u := higher (pop a (i*j)) i j
        have v := (lower a (i*j) i).1
        have w := (lower a (i*j) j).1
        omega
      · by_contra! gap
        apply bad
        apply back (remove hr a hi)
        apply back (hr.mul_right _ (remove hr (pop a i) hj))
        rw [mul_assoc,mul_comm j i,← push_word _ _ h]
        apply next
        rw [up _ h]
        have d := down a hi
        have d' := down (pop a i) hj
        have u := (lower a i j).2
        have v := (lower a i (i*j)).1
        have w := (lower (pop a i) j (i*j)).1
        omega

/-- One lower bound on the powers of C pays for all required lower
quotes. To enforce a lower quote on i, it suffices to supply the rest
of C at the complementary cost. -/
lemma keep [SupDistrib A] (hr : Compatible R) (hd : Budget R D)
    (p : A → ℝ) (s : Finset A)
    (given : ∀ i ∈ s, D i (p i)) (L : ℝ) (pos : 0 < L)
    (bounds : ∀ i ∈ s, L * p i ≤ hi i)
    (marked : ∀ i ∈ s, 0 < lo i →
      ∃ u b, R C (i*u) ∧ D u b ∧ L*b + (lo i:ℝ) ≤ L*w)
    (he : ∀ i ∈ s, ∀ t : Finset A, t ⊆ s → E i t → ∃ ht : t.Nonempty, R i (t.sup' ht id))
    (loss : ℝ) (k : ℕ) (large : (energy s hi : ℝ) + 2*L*loss < k)
    (safe : ∀ b, D (C^k) b → w*k ≤ b+loss) :
    ∃ a, Row s lo hi E a := by
  let F (i : A) (c : ℝ) := ∃ b, D i b ∧ c = 2*L*b
  have hf : Budget R F := {
    one := ⟨0,hd.one,by ring⟩
    mono := by rintro _ _ _ r ⟨b,t,e⟩; exact ⟨b,hd.mono r t,e⟩
    mul := by
      rintro _ _ _ _ ⟨b,t,rfl⟩ ⟨c,u,rfl⟩
      exact ⟨_,hd.mul t u,(mul_add ..).symm⟩
    sup := by
      rintro _ _ _ _ ⟨b,t,rfl⟩ ⟨c,u,rfl⟩
      exact ⟨_,hd.sup t u,(mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2*L)).symm⟩
  }
  by_contra! stop
  obtain ⟨_,⟨b,t,rfl⟩,lt⟩ :=
    settle (C:=C) (w:=2*L*w) hr hf
      (fun i h => ⟨_,⟨_,given i h,rfl⟩,by linarith only [bounds i h]⟩)
      (fun i h g => by
        obtain ⟨u,b,r,paid,le⟩ := marked i h g
        exact ⟨u,_,r,⟨b,paid,rfl⟩,by linarith only [le]⟩) he stop k (fun _ => 0)
  simp only [word,pow_zero,Finset.prod_const_one,mul_one] at t
  rw [show energy s (fun _ => 0) = 0 by simp [energy],Nat.cast_zero] at lt
  have low := mul_le_mul_of_nonneg_left (safe _ t) (show 0 ≤ 2*L by positivity)
  linarith only [lt,low,large]

end Units
end OAI.NumberTheory.Transcendence.Tensor.Tropical
