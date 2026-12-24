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
    (s : Finset M) (a : M → ℕ)

def word := ∏ i ∈ s, i ^ a i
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
  have e : (∑ y ∈ s.erase i, push a i y ^ 2) = ∑ y ∈ s.erase i, a y ^ 2 :=
    Finset.sum_congr rfl fun y hy => by
      rw [push,Function.update_of_ne (Finset.mem_erase.mp hy).1]
  unfold energy
  rw [← s.add_sum_erase _ h,← s.add_sum_erase (fun y => a y ^ 2) h,e,
    push,Function.update_self]
  ring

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

/-- A tree at state (k,a) pays for k more reference copies and the
word of multiplicities a. Its last two arguments bound, on every
path, the number of steps and the sum of charges. A missing factor
is inserted only for the current operation, so removal saturates at 0. -/
inductive Replacement (s : Finset A) (u : A → ℝ) (last : ℝ)
    (buy : A → ℝ → Prop) (rules : A → Finset A → (A → ℝ) → Prop) :
    ℕ → (A → ℕ) → ℕ → ℝ → Prop where
  | pay {k : ℕ} {a : A → ℕ} {d b} (cost : (k:ℝ)*last + ∑ i ∈ s, (a i:ℝ)*u i ≤ b) :
      Replacement s u last buy rules k a d b
  | load {k a d b i t} (hi : i ∈ s) (ok : buy i t)
      (next : Replacement s u last buy rules k (push a i) d (b-t)) :
      Replacement s u last buy rules (k+1) a (d+1) b
  | remove {k a d b i} (hi : i ∈ s)
      (next : Replacement s u last buy rules k (pop a i) d (b-u i)) :
      Replacement s u last buy rules k a (d+1) b
  | split {k a d b i j} (hi : i ∈ s) (hj : j ∈ s) (hij : i*j ∈ s)
      (next : Replacement s u last buy rules k (push (push (pop a (i*j)) i) j) d b) :
      Replacement s u last buy rules k a (d+1) b
  | join {k a d b i j} (hi : i ∈ s) (hj : j ∈ s) (hij : i*j ∈ s)
      (next : Replacement s u last buy rules k (push (pop (pop a i) j) (i*j)) d b) :
      Replacement s u last buy rules k a (d+1) b
  | branch {k a d b i t c} (hi : i ∈ s) (sub : t ⊆ s) (rule : rules i t c)
      (next : ∀ j ∈ t, Replacement s u last buy rules k (push (pop a i) j) d (b-c j)) :
      Replacement s u last buy rules k a (d+1) b

variable {u L : A → ℝ} {h last q : ℝ} {buy : A → ℝ → Prop}
  {rules : A → Finset A → (A → ℝ) → Prop}

def quote (h : ℝ) (a : A → ℕ) (i : A) := 2*h*(a i:ℝ)
def chargeBound (s : Finset A) (L : A → ℝ) (h : ℝ) := ∑ i ∈ s, L i ^ 2/(4*h)

structure Accurate (s : Finset A) (u : A → ℝ) (h : ℝ)
    (rules : A → Finset A → (A → ℝ) → Prop) (a : A → ℕ) : Prop where
  cap : ∀ i ∈ s, quote h a i < u i + 2*h
  replace : ∀ i ∈ s, ∀ t ⊆ s, ∀ c, rules i t c →
    ∃ j ∈ t, quote h a i < quote h a j + c j + 3*h
  prod : ∀ i ∈ s, ∀ j ∈ s, i*j ∈ s →
    |quote h a (i*j) - quote h a i - quote h a j| < 6*h

omit [CommMonoid A] [SemilatticeSup A] in
lemma change_up (_hp : 0 < h) (a : A → ℕ) {i : A} (hi : i ∈ s) :
    h*energy s (push a i) = h*energy s a + quote h a i + h := by
  rw [up a hi]
  unfold quote
  push_cast
  ring

omit [CommMonoid A] [SemilatticeSup A] in
lemma change_down (hp : 0 < h) (a : A → ℕ) {i : A} (hi : i ∈ s) :
    h*energy s (pop a i) + quote h a i ≤ h*energy s a + h := by
  have e : (energy s (pop a i):ℝ)+2*(a i:ℝ) ≤ (energy s a:ℝ)+1 := by
    exact_mod_cast down a hi
  unfold quote
  linarith only [mul_le_mul_of_nonneg_left e hp.le]

omit [CommMonoid A] [SemilatticeSup A] in
lemma quote_drop (hp : 0 < h) (a : A → ℕ) (i j : A) :
    quote h (pop a i) j ≤ quote h a j ∧ quote h a j ≤ quote h (pop a i) j + 2*h := by
  have hi : (pop a i j:ℝ) ≤ a j := by exact_mod_cast (lower a i j).1
  have lo : (a j:ℝ) ≤ (pop a i j:ℝ)+1 := by exact_mod_cast (lower a i j).2
  unfold quote
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hi hp.le,mul_le_mul_of_nonneg_left lo hp.le]

omit [CommMonoid A] [SemilatticeSup A] in
lemma quote_push (hp : 0 < h) (a : A → ℕ) (i j : A) :
    quote h (push a i) j ≤ quote h a j + 2*h := by
  have e : (push a i j:ℝ) ≤ (a j:ℝ)+1 := by exact_mod_cast higher a i j
  unfold quote
  linarith only [mul_le_mul_of_nonneg_left e hp.le]

omit [CommMonoid A] [SemilatticeSup A] in
lemma finish (hp : 0 < h) (caps : ∀ i ∈ s, u i ≤ L i) (a : A → ℕ) :
    (∑ i ∈ s, (a i:ℝ)*u i) ≤ h*energy s a + chargeBound s L h := by
  simp only [chargeBound,energy,Nat.cast_sum,Nat.cast_pow,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 4*h)]
  nlinarith only [sq_nonneg (2*h*(a i:ℝ)-L i),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (caps i hi)
      (Nat.cast_nonneg (α:=ℝ) (a i))) hp.le]

omit [SemilatticeSup A] in
set_option maxHeartbeats 620000 in
/-- At a passing row, one reference copy can be converted to a letter
with the stated charge. At a failing row, the cost plus the square
sum drops by at least h. The number of steps is fixed in advance. -/
theorem settle (hp : 0 < h) (caps : ∀ i ∈ s, u i ≤ L i)
    (accept : ∀ a, Accurate s u h rules a →
      ∃ i ∈ s, ∃ t, buy i t ∧ t + quote h a i + h ≤ q)
    (k : ℕ) (a : A → ℕ) (d : ℕ) (b : ℝ)
    (fuel : k ≤ d)
    (budget : (k:ℝ)*q + h*energy s a + chargeBound s L h ≤ b)
    (stop : (k:ℝ)*max q last + h*energy s a + chargeBound s L h ≤ b + (d-k:ℕ)*h) :
    Replacement s u last buy rules k a d b := by
  induction d generalizing a b k with
  | zero =>
    have := Nat.eq_zero_of_le_zero fuel
    subst k
    exact .pay (le_trans (by simp only [Nat.cast_zero,zero_mul,zero_add];exact finish hp caps a)
      (by simpa using budget))
  | succ d ih =>
    by_cases done : k = d+1
    · subst k
      apply Replacement.pay
      rw [tsub_self,Nat.cast_zero,zero_mul,add_zero] at stop
      exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_right q last)
        (Nat.cast_nonneg _)) (finish hp caps a)).trans (by rw [←add_assoc]; exact stop)
    have left : k ≤ d := by omega
    by_cases empty : k=0
    · subst k
      apply Replacement.pay
      simpa using (finish hp caps a).trans (by simpa using budget : h*energy s a + chargeBound s L h ≤ b)
    have next (z : A → ℕ) (c : ℝ)
        (gain : c + h*energy s z + h ≤ h*energy s a) :
        Replacement s u last buy rules k z d (b-c) := by
      have eq : ((↑(d+1-k:ℕ)):ℝ) = (↑(d-k:ℕ):ℝ)+1 := by exact_mod_cast (show d+1-k=d-k+1 by omega)
      rw [eq] at stop
      exact ih _ _ _ left (by linarith only [budget,gain,hp]) (by linarith only [stop,gain])
    by_cases hit : Accurate s u h rules a
    · obtain ⟨i,hi,t,load,pay⟩ := accept a hit
      cases k with
      | zero => contradiction
      | succ k =>
        apply Replacement.load hi load
        rw [Nat.cast_succ,Nat.succ_sub_succ_eq_sub] at stop
        rw [Nat.cast_succ] at budget
        apply ih _ _ _ (by omega)
        · linarith only [budget,pay,change_up hp a hi]
        · linarith only [stop,pay,change_up hp a hi,le_max_left q last]
    by_contra bad
    apply hit
    constructor
    · intro i hi
      by_contra! over
      exact bad (.remove hi (next (pop a i) (u i) (by
        linarith only [over,change_down hp a hi])))
    · intro i hi t sub c rule
      by_contra! all
      apply bad
      apply Replacement.branch hi sub rule
      intro j hj
      apply next
      linarith only [change_down hp a hi,change_up hp (pop a i) (sub hj),
        (quote_drop hp a i j).1,all j hj]
    · intro i hi j hj hk
      apply abs_lt.mpr
      constructor
      · by_contra! over
        apply bad
        apply Replacement.join hi hj hk
        rw [←sub_zero b]
        apply next
        linarith only [change_down hp a hi,change_down hp (pop a i) hj,
          change_up hp (pop (pop a i) j) hk,(quote_drop hp a i j).2,
          (quote_drop hp a i (i*j)).1,(quote_drop hp (pop a i) j (i*j)).1,over]
      · by_contra! over
        apply bad
        apply Replacement.split hi hj hk
        rw [←sub_zero b]
        apply next
        linarith only [change_down hp a hk,change_up hp (pop a (i*j)) hi,
          change_up hp (push (pop a (i*j)) i) hj,(quote_push hp (pop a (i*j)) i j),
          (quote_drop hp a (i*j) i).1,(quote_drop hp a (i*j) j).1,over]


omit [SemilatticeSup A] in
/-- Start with no auxiliary factors. There are m ordinary moves per
copy in addition to the transfers. -/
theorem build (hp : 0 < h) (caps : ∀ i ∈ s, u i ≤ L i)
    (accept : ∀ a, Accurate s u h rules a →
      ∃ i ∈ s, ∃ t, buy i t ∧ t + quote h a i + h ≤ q)
    (N m : ℕ) (enough : last ≤ q + m*h) :
    Replacement s u last buy rules N (fun _ => 0) (N*(m+1))
      (N*q + chargeBound s L h) := by
  have start : energy s (fun _ => 0) = 0 := by simp [energy]
  apply settle hp caps accept
  · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · rw [start,Nat.cast_zero,mul_zero,add_zero]
  · rw [start,Nat.cast_zero,mul_zero,add_zero,Nat.mul_succ,Nat.add_sub_cancel,Nat.cast_mul]
    have hi : max q last ≤ q+m*h := max_le (le_add_of_nonneg_right (by positivity)) enough
    linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) N)]

/-- Interpret each branch in the original comparison. A list of
alternatives costs only the largest of its individual upper bounds. -/
theorem evaluate [SupDistrib A] (hr : Compatible R) (hd : Budget R D)
    (top : ∀ i ∈ s, ∃ b, D i b ∧ b ≤ u i)
    (draw : ∀ i t, buy i t → ∃ y, R C (i*y) ∧ D y t)
    (tail : ∃ b, D C b ∧ b ≤ last)
    (he : ∀ i ∈ s, ∀ t : Finset A, t ⊆ s → ∀ c, rules i t c →
      ∃ ht : t.Nonempty, R i (t.sup' ht id) ∧ (∀ j ∈ t, 0 ≤ c j))
    {k a d b} (tree : Replacement s u last buy rules k a d b) :
    ∃ r, D (C^k * word s a) r ∧ r ≤ b := by
  have power (i r) (ok : D i r) (n : ℕ) : D (i^n) (n*r) := by
    induction n with
    | zero => simpa using hd.one
    | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact hd.mul ih ok
  induction tree with
  | @pay k a d b cost =>
    obtain ⟨t,pa,low⟩ := tail
    choose! c pay small using top
    refine ⟨_,hd.mul (power _ _ pa k) (hd.prod (b:=fun i => a i * c i)
      (fun i h => power i _ (pay i h) _)),le_trans ?_ cost⟩
    exact add_le_add (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _))
      (Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left (small i h) (Nat.cast_nonneg _))
  | @load k a _ b i t hi ok _ ih =>
    obtain ⟨y,law,paid⟩ := draw i t ok
    obtain ⟨j,p,g⟩ := ih
    rw [push_word _ _ hi] at p
    refine ⟨j+t,hd.mono ?_ (hd.mul p paid),(le_sub_iff_add_le.mp g)⟩
    rw [pow_succ]
    convert hr.mul_right (word s a) (hr.mul_left (C^k) law) using 1
    ac_rfl
  | @remove k a _ b i hi _ ih =>
    obtain ⟨t,f,h⟩ := top i hi
    obtain ⟨j,p,g⟩ := ih
    refine ⟨j+t,hd.mono (hr.mul_left _ (remove hr a hi)) ?_,by linarith only [g,h]⟩
    rw [←mul_assoc];exact hd.mul p f
  | @split k a _ b i j hi hj hij _ ih =>
    obtain ⟨t,f,h⟩ := ih
    rw [push_word _ _ hj,push_word _ _ hi,mul_assoc (word s _)] at f
    exact ⟨_,hd.mono (hr.mul_left _ (remove hr a hij)) f,h⟩
  | @join k a _ b i j hi hj hij _ ih =>
    obtain ⟨t,f,h⟩ := ih
    refine ⟨_,hd.mono (hr.mul_left _ (remove hr a hi))
      (hd.mono (hr.mul_left _ (hr.mul_right _ (remove hr (pop a i) hj))) ?_),h⟩
    rw [mul_assoc (word s _),mul_comm j i,← push_word _ _ hij]
    exact f
  | @branch k a _ b i t c hi sub rule _ ih =>
    obtain ⟨ne,cover,pos⟩ := he i hi t sub c rule
    suffices ∃ z, D (C^k * (word s (pop a i)*t.sup' ne id)) z ∧ z ≤ b by
      obtain ⟨z,f,h⟩ := this
      exact ⟨_,hd.mono (hr.mul_left _ (remove hr a hi))
        (hd.mono (hr.mul_left _ (hr.mul_left _ cover)) f),h⟩
    refine Finset.sup'_induction ne id
      (p:=fun y => ∃ z, D (C^k * (word s (pop a i)*y)) z ∧ z ≤ b) ?_ ?_
    · rintro _ ⟨j,hj,lj⟩ _ ⟨l,hl,ll⟩
      rw [SupDistrib.mul_sup,SupDistrib.mul_sup]
      exact ⟨_,hd.sup hj hl,max_le lj ll⟩
    · intro j hj
      obtain ⟨z,f,h⟩ := ih j hj
      rw [id_eq,←push_word _ _ (sub hj)]
      exact ⟨_,f,h.trans (sub_le_self _ (pos j hj))⟩


set_option maxHeartbeats 500000 in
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
  let u := fun i => 2*(hi i:ℝ)
  let q := 2*L*w-1
  let buy := fun i t => ∃ y, R C (i*y) ∧ F y t
  let rules := fun i (t : Finset A) (c : A → ℝ) => E i t ∧ c = (fun _ => 0)
  have draw (a : A → ℕ) (ok : Accurate s u 1 rules a) :
      ∃ i ∈ s, ∃ d, buy i d ∧ d + quote 1 a i + 1 ≤ q := by
    have low : ∃ i ∈ s, a i < lo i := by
      by_contra! deny
      apply stop a
      refine ⟨deny,?_,?_,?_⟩
      · intro i h
        have le := ok.cap i h
        unfold quote u at le
        exact Nat.le_of_lt_succ (by exact_mod_cast (show (a i:ℝ) < hi i+1 by linarith))
      · intro i h t sub e
        obtain ⟨j,hj,le⟩ := ok.replace i h t sub (fun _ => 0) ⟨e,rfl⟩
        unfold quote at le
        refine ⟨j,hj, Nat.le_of_lt_succ ?_⟩
        exact_mod_cast (show (a i:ℝ) < (a j:ℝ)+1+1 by linarith)
      · intro i hi j hj h
        have cmp := abs_lt.mp (ok.prod i hi j hj h)
        unfold quote at cmp
        constructor
        · apply Nat.le_of_lt_succ
          exact_mod_cast (show (a (i*j):ℝ) < (a i:ℝ)+a j+2+1 by linarith)
        · apply Nat.le_of_lt_succ
          exact_mod_cast (show (a i:ℝ)+a j < (a (i*j):ℝ)+2+1 by linarith)
    obtain ⟨i,h,miss⟩ := low
    obtain ⟨y,b,t,proof,le⟩ := marked i h (lt_of_le_of_lt (Nat.zero_le _) miss)
    refine ⟨i,h,_,⟨y,t,b,proof,rfl⟩,?_⟩
    have less : (a i:ℝ)+1 ≤ lo i := by exact_mod_cast miss
    unfold q quote
    linarith only [le,less]
  have initial : Accurate s u 1 rules (fun _ => 0) := by
    constructor
    · intro i _;simp [u,quote];positivity
    · rintro i hi t sub c ⟨hit,rfl⟩
      obtain ⟨ne,_⟩ := he i hi t sub hit
      obtain ⟨j,hj⟩ := ne
      exact ⟨j,hj,by norm_num [quote]⟩
    · intro i hi j hj h;norm_num [quote]
  obtain ⟨i,mem,d,⟨y,law,pay⟩,_⟩ := draw _ initial
  have top (i) (hi : i ∈ s) : ∃ b, F i b ∧ b ≤ u i :=
    ⟨_,⟨_,given i hi,rfl⟩,by unfold u;linarith only [bounds i hi]⟩
  obtain ⟨b,fee,_⟩ := top i mem
  have tail : F C (b+d) := hf.mono law (hf.mul fee pay)
  let m := ⌈b+d-q⌉₊
  have enough : b+d ≤ q+(m:ℝ)*1 := by
    linarith only [show b+d-q ≤ (m:ℝ) from Nat.le_ceil _]
  have tree := build zero_lt_one (L:=u) (fun i _ => le_rfl) draw k m enough
  have use := evaluate hr hf top (fun _ _ h => h) ⟨_,tail,le_rfl⟩
    (fun i hi t sub c h => by
      obtain ⟨hit,rfl⟩ := h
      obtain ⟨ne,v⟩ := he i hi t sub hit
      exact ⟨ne,v,fun _ _ => le_rfl⟩) tree
  obtain ⟨_,⟨a,paid,rfl⟩,lt⟩ := use
  simp only [word,pow_zero,Finset.prod_const_one,mul_one] at paid
  have cost : chargeBound s u 1 = (energy s hi:ℝ) := by
    simp only [chargeBound,u,energy,Nat.cast_sum,Nat.cast_pow]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [cost] at lt
  have low := mul_le_mul_of_nonneg_left (safe _ paid) (show 0 ≤ 2*L by positivity)
  unfold q at lt
  linarith only [lt,low,large]


end Units
end OAI.NumberTheory.Transcendence.Tensor.Tropical
