module

public import RH.Tensor.Crossing.States
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Hom.Set
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Finsupp.Order
import Mathlib.Order.Interval.Finset.Fin

/-! Two Vandermonde factors turn the kernel into a determinant. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset MvPolynomial

abbrev Exp (N : ℕ) := Fin N →₀ ℕ
abbrev Rows (N : ℕ) := MvPolynomial (Fin N) (MvPolynomial (Fin N) ℤ)

noncomputable def kernel (N : ℕ) : Rows N :=
  ∏ i : Fin N, ∏ j : Fin N, (1 - X i * C (X j))

abbrev Reader (ι : Type) := (ι →₀ ℕ) →₀ ℤ
noncomputable def read {N : ℕ} {S : Type} [CommRing S] (L : Reader (Fin N)) (p : MvPolynomial (Fin N) S) :=
  L.sum (fun a ca => ca • p.coeff a)
def bounded {N : ℕ} (H : ℕ) (L : Reader (Fin N)) : Prop := ∀ a ∈ L.support, a.degree ≤ H

namespace Direct
open Equiv
variable {N : ℕ}

def pack {ι : Type} [Fintype ι] (f : ι → ℕ) : ι →₀ ℕ := ⟨univ.filter (fun i => f i ≠ 0),f,by simp⟩
@[simp] lemma pack_apply {ι : Type} [Fintype ι] (f : ι → ℕ) (i : ι) : pack f i = f i := rfl

variable {I B : Type} [Fintype I] [DecidableEq B]

/-- Collect all integer weights assigned to the same exponent. -/
def pool (a : I → B) (c : I → ℤ) : B →₀ ℤ :=
  let w := fun b => ∑ i, if a i = b then c i else 0
  ⟨(univ.image a).filter (fun b => w b ≠ 0), w, by
    intro b
    rw [mem_filter]
    refine and_iff_right_of_imp fun nz => ?_
    by_contra no
    apply nz
    exact sum_eq_zero fun i _ => ite_eq_right (fun e => no (mem_image.mpr ⟨i,mem_univ _,e⟩))⟩

theorem pool_eq (a : I → B) (c : I → ℤ) :
    pool a c = ∑ i, Finsupp.single (a i) (c i) := by
  ext b
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rfl

variable {H : ℕ}

/-- The length of column j, with j starting at zero. -/
def height (s : State) (j : ℕ) := ∑ i ∈ s.support, if j ≤ i then s i else 0

lemma height_le (s : State) (j : ℕ) : height s j ≤ weight s := by
  refine sum_le_sum fun i _ => ?_
  split
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

lemma order (s : State) : Antitone (height s) := by
  intro j k le
  exact sum_le_sum fun i _ => by split_ifs <;> omega

lemma recover (s : State) (j : ℕ) : height s j = height s (j+1) + s j := by
  have step : ∑ i ∈ s.support, (if j=i then s i else 0) = s j := by
    rw [sum_ite_eq]
    split
    · rfl
    · exact (Finsupp.notMem_support_iff.mp ‹_›).symm
  unfold height
  conv_rhs => rhs;rw [← step]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega


/-- Add the column lengths to 0,...,N−1 so that the slots increase strictly. -/
def slot (s : State) (h : weight s ≤ N) (i : Fin N) : Fin (N+N) :=
  ⟨i.val + height s i.rev.val,Nat.add_lt_add_of_lt_of_le i.isLt ((height_le _ _).trans h)⟩

lemma inc (s : State) (h : weight s ≤ N) : StrictMono (slot s h) := by
  intro i j le
  exact Nat.add_lt_add_of_lt_of_le le (order s (by simp only [Fin.val_rev]; omega))

lemma left_inj {s t : State} {hs : weight s ≤ N} {ht : weight t ≤ N}
    (eq : slot s hs = slot t ht) : s = t := by
  have same (j : ℕ) : height s j = height t j := by
    by_cases h : j < N
    · have q := congrArg Fin.val (congrFun eq (Fin.rev ⟨j,h⟩))
      simpa only [slot,Fin.rev_rev,Nat.add_right_inj] using q
    have z (u : State) (hu : weight u ≤ N) : height u j = 0 := by
      exact sum_eq_zero fun i hi => ite_eq_right ((support_lt hi).trans_le hu |>.trans_le (le_of_not_gt h) |>.not_ge)
    rw [z s hs,z t ht]
  ext j
  have e := same j
  rw [recover s, recover t, same (j+1)] at e
  exact Nat.add_left_cancel e

def holes (s : State) (h : weight s ≤ N) : Fin N ↪o Fin (N+N) :=
  (univ.image (slot s h))ᶜ.orderEmbOfFin (by
    rw [card_compl,card_image_of_injective _ (inc s h).injective]
    simp)

/-- The unused columns are read in reverse so that both exponent vectors increase. -/
def code (s : State) (h : weight s ≤ N) : Perm (Fin (N+N)) :=
  let f := Fin.append (slot s h) (fun j => holes s h j.rev)
  have bij : Function.Bijective f := by
    refine Finite.injective_iff_bijective.mp (Fin.append_injective_iff.mpr
      ⟨(inc s h).injective,(holes s h).injective.comp Fin.revPerm.injective,fun i j e => ?_⟩)
    have t : holes s h j.rev ∈ (univ.image (slot s h))ᶜ := orderEmbOfFin_mem _ _ _
    exact mem_compl.mp t (mem_image.mpr ⟨i,mem_univ _,e⟩)
  ⟨f,Fintype.bijInv bij,Fintype.leftInverse_bijInv bij,Fintype.rightInverse_bijInv bij⟩

@[simp] lemma code_left (s : State) (h : weight s ≤ N) (i : Fin N) :
    code s h (Fin.castAdd N i) = slot s h i :=
  Fin.append_left (slot s h) (fun j : Fin N => holes s h j.rev) i

def high (f : Perm (Fin (N+N))) : Exp N := pack (fun i => (f (Fin.castAdd N i)).val)
def low (f : Perm (Fin (N+N))) : Exp N := pack (fun i => (f (Fin.natAdd N i)).rev.val)

lemma high_degree (s : State) (h : weight s ≤ N) :
    (high (code s h)).degree = (∑ i : Fin N, i.val) + weight s := by
  rw [Finsupp.degree_eq_sum]
  simp only [high,pack_apply,code_left,slot,sum_add_distrib]
  congr 1
  rw [show (∑ i : Fin N, height s i.rev.val) = ∑ i : Fin N, height s i.val from
    Equiv.sum_comp Fin.revPerm (fun i : Fin N => height s i.val)]
  unfold height weight
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have e : univ.filter (fun j : Fin N => j.val ≤ i) = Iic (⟨i,(support_lt hi).trans_le h⟩:Fin N) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Iic,Fin.le_def]
  rw [← sum_filter,e,sum_const,Fin.card_Iic,smul_eq_mul]

lemma low_degree (s : State) (h : weight s ≤ N) :
    (low (code s h)).degree = (∑ i : Fin N, i.val) + weight s := by
  let f := code s h
  have all := Equiv.sum_comp f Fin.val
  rw [Fin.sum_univ_add,Fin.sum_univ_add (f:=Fin.val)] at all
  have rev : (∑ j : Fin N, (f (Fin.natAdd N j)).rev.val) + (∑ j : Fin N, (f (Fin.natAdd N j)).val) =
      (∑ j : Fin N, j.rev.val) + ∑ j : Fin N, (Fin.natAdd N j).val := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Fin.val_rev,Fin.val_rev,Fin.val_natAdd]
    omega
  rw [show (∑ j : Fin N, j.rev.val) = ∑ j : Fin N, j.val from Equiv.sum_comp Fin.revPerm Fin.val] at rev
  have highEq := high_degree s h
  rw [Finsupp.degree_eq_sum] at highEq ⊢
  change (∑ i : Fin N, (f (Fin.castAdd N i)).val) = _ at highEq
  change (∑ i : Fin N, (f (Fin.natAdd N i)).rev.val) = _
  simp only [Fin.val_castAdd] at all
  omega


private lemma sides (f : Perm (Fin (N+N))) :
    Set.range (fun i : Fin N => f (Fin.castAdd N i)) =
    (Set.range (fun j : Fin N => f (Fin.natAdd N j)))ᶜ := by
  ext i
  obtain ⟨j,rfl⟩ := f.surjective i
  cases j using Fin.addCases <;> simp [Set.mem_range,Fin.ext_iff] <;> omega

lemma matched (s t : State) (hs : weight s ≤ N) (ht : weight t ≤ N)
    {f : Perm (Fin (N+N))} (l : high f = high (code s hs)) (r : low f = low (code t ht)) :
    s = t ∧ f = code s hs := by
  have e (i : Fin N) : f (Fin.castAdd N i) = slot s hs i := by
    apply Fin.ext
    simpa only [high,pack_apply,code_left] using congrArg (fun a : Exp N => a i) l
  have g (j : Fin N) : f (Fin.natAdd N j) = code t ht (Fin.natAdd N j) := by
    have v := congrArg (fun a : Exp N => a j) r
    simpa only [low,pack_apply,← Fin.ext_iff,Fin.rev_inj] using v
  have same := sides f
  simp only [e,g,← sides (code t ht),code_left] at same
  have st := left_inj (StrictMono.eq_of_range_eq (inc s hs) (inc t ht) same)
  subst t
  exact ⟨rfl,Equiv.ext fun i => by cases i using Fin.addCases <;> simp only [e,g,code_left]⟩


open Matrix

noncomputable def delta (N : ℕ) (R : Type) [CommRing R] (rev : Bool) : MvPolynomial (Fin N) R :=
  (projVandermonde (if rev then 1 else X) (if rev then X else 1)).det

private lemma merge {R : Type} [CommRing R] (x y : Fin N → R) :
    (projVandermonde (Fin.append x 1) (Fin.append 1 y)).det =
      (∏ i, ∏ j, (1-x i*y j)) *
        (projVandermonde x 1).det * (projVandermonde 1 y).det := by
  have full {n : ℕ} (i : Fin n) (f : Fin n → R) :
      ∏ j ∈ Ioi i, f j = ∏ j, if i < j then f j else 1 := by
    rw [← prod_filter,show univ.filter (i < ·) = Ioi i by ext; simp]
  have lt (i j : Fin N) : Fin.castAdd N i < Fin.natAdd N j := by
    rw [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd];omega
  simp only [det_projVandermonde,full,Fin.prod_univ_add,
    Fin.append_left,Fin.append_right,(show ∀ i j : Fin N, Fin.castAdd N i < Fin.castAdd N j ↔ i < j from fun _ _ => .rfl),
    Fin.natAdd_lt_natAdd_iff,lt,fun i j => (lt i j).not_gt,↓reduceIte,
    Pi.one_apply,one_mul,mul_one,Finset.prod_const_one,prod_mul_distrib]
  ac_rfl

private lemma twice (N : ℕ) :
    kernel N * delta N (MvPolynomial (Fin N) ℤ) false * C (delta N ℤ true) =
    (projVandermonde (Fin.append (X : Fin N → Rows N) 1) (Fin.append 1 fun j : Fin N => C (X j))).det := by
  rw [merge]
  simp only [kernel,delta,Bool.false_eq_true,↓reduceIte,RingHom.map_det,← projVandermonde_map,
    Pi.one_apply,map_one]
  rfl


private lemma word {R : Type} [CommSemiring R] (f : Fin N → ℕ) :
    (∏ i, (X i : MvPolynomial _ R)^f i) = monomial (pack f) 1 := by
  have e : Finsupp.indicator univ (fun i _ => f i) = pack f := by
    ext j
    simp [Finsupp.indicator]
  rw [prod_X_pow f,e]

def expo (rev : Bool) (f : Perm (Fin N)) : Exp N :=
  pack (fun i => if rev then (f i).rev.val else (f i).val)

private lemma delta_sum {R : Type} [CommRing R] (rev : Bool) :
    delta N R rev = ∑ f : Perm (Fin N),
      (f.sign : ℤ) • monomial (expo rev f) (1:R) := by
  rw [delta, ← det_transpose,det_apply']
  refine sum_congr rfl fun f _ => ?_
  rw [zsmul_eq_mul]
  congr 1
  cases rev <;> simp only [transpose_apply,projVandermonde_apply,Pi.one_apply,
    Bool.false_eq_true,↓reduceIte,one_pow,one_mul,mul_one,expo] <;> exact word _

private lemma combined (N : ℕ) :
    kernel N * delta N (MvPolynomial (Fin N) ℤ) false * C (delta N ℤ true) =
    ∑ f : Perm (Fin (N+N)), (f.sign : ℤ) • (monomial (high f) (monomial (low f) 1) : Rows N) := by
  rw [twice,← det_transpose,det_apply']
  refine sum_congr rfl fun f _ => ?_
  rw [zsmul_eq_mul]
  congr 1
  simp only [Fin.prod_univ_add,transpose_apply,projVandermonde_apply,Fin.append_left,
    Fin.append_right, Pi.one_apply,one_pow,one_mul,mul_one,← map_pow,← map_prod]
  rw [word,word,mul_comm,C_mul_monomial,mul_one]
  rfl

/-- The two nested coefficients fix each of the 2N column assignments. -/
lemma pivot (s t : State) (hs : weight s ≤ N) (ht : weight t ≤ N) :
    (((kernel N * delta N (MvPolynomial (Fin N) ℤ) false * C (delta N ℤ true)).coeff
      (high (code s hs))).coeff (low (code t ht))) = if s=t then ((code s hs).sign : ℤ) else 0 := by
  rw [combined,coeff_sum,coeff_sum,sum_eq_single (code s hs)]
  · by_cases e : s=t
    · subst t
      simp only [coeff_smul,coeff_monomial,↓reduceIte,smul_eq_mul,mul_one]
    · have ne : low (code s hs) ≠ low (code t ht) := fun a => e (matched s t hs ht rfl a).1
      simp only [coeff_smul,coeff_monomial,e,ne,↓reduceIte,smul_zero]
  · intro f _ ne
    simp only [coeff_smul,coeff_monomial]
    split
    · next h =>
      rw [coeff_monomial,ite_eq_right (fun eq => ne (matched s t hs ht h eq).2),smul_zero]
    · simp
  · simp


/-- Choose each image among the unused columns that pass the exponent bound. -/
def allowed : {n : ℕ} → (Fin n → Fin n → Bool) → Finset (Perm (Fin n))
  | 0, _ => {1}
  | n+1, test =>
    (univ.filter fun j => test 0 j).biUnion fun j =>
      (allowed (n:=n) (fun a b => test a.succ (swap 0 j b.succ))).image fun f =>
        Perm.decomposeFin.symm (j,f)

lemma allowed_iff (test : Fin N → Fin N → Bool) (f : Perm (Fin N)) :
    f ∈ allowed test ↔ ∀ i, test i (f i) := by
  induction N with
  | zero => simp [allowed,Subsingleton.elim f 1]
  | succ n ih =>
    obtain ⟨⟨j,g⟩,rfl⟩ := Perm.decomposeFin.symm.surjective f
    simp only [allowed,mem_biUnion,mem_filter,mem_univ,true_and,mem_image,ih,
      Equiv.apply_eq_iff_eq,Prod.mk.injEq,Fin.forall_fin_succ,
      Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ]
    aesop

def fits (rev : Bool) (a : Exp N) :=
  allowed fun i j => decide ((if rev then j.rev.val else j.val) ≤ a i)

lemma fits_iff (rev : Bool) (a : Exp N) (f : Perm (Fin N)) :
    f ∈ fits rev a ↔ expo rev f ≤ a := by
  simp only [fits,allowed_iff,decide_eq_true_eq]
  rfl

def diff (a b : Exp N) := pack (fun i => a i - b i)

lemma diff_eq (a b : Exp N) : diff a b = a - b := by ext; rfl

def alt (rev : Bool) (w : ℤ) (a : Exp N) : Reader (Fin N) :=
  pool (fun f : ↥(fits rev a) => diff a (expo rev f.val)) (fun f => w * (f.val.sign : ℤ))

lemma expo_degree (rev : Bool) (f : Perm (Fin N)) :
    (expo rev f).degree = ∑ i : Fin N, i.val := by
  rw [Finsupp.degree_eq_sum]
  cases rev
  · exact Equiv.sum_comp f Fin.val
  · exact Equiv.sum_comp (f.trans Fin.revPerm) Fin.val

/-- The alternant contributes exactly the extra degree of the requested index. -/
lemma alt_bound (rev : Bool) (w : ℤ) (a : Exp N) (h : a.degree ≤ (∑ i : Fin N, i.val) + H) :
    bounded H (alt rev w a) := by
  intro i hi
  rw [alt,pool_eq] at hi
  obtain ⟨f,_,hf⟩ := mem_biUnion.mp (Finsupp.support_finsetSum hi)
  rw [mem_singleton.mp (Finsupp.support_single_subset hf),diff_eq]
  have e := congrArg Finsupp.degree (tsub_add_cancel_of_le ((fits_iff _ _ _).mp f.property))
  rw [map_add,expo_degree] at e
  omega

lemma alt_eval {S : Type} [CommRing S] (rev : Bool) (w : ℤ) (a : Exp N)
    (p : MvPolynomial (Fin N) S) :
    read (alt rev w a) p = w • (p * delta N S rev).coeff a := by
  rw [read,alt,pool_eq,← Finsupp.sum_finsetSum_index (by simp) (by intros;rw[add_smul]),
     delta_sum,mul_sum,coeff_sum,smul_sum]
  rw [← Finset.sum_subtype (p:=fun f => f ∈ fits rev a)
    (univ.filter fun f => expo rev f ≤ a) (fun _ => by simp [fits_iff])
    (fun f => (Finsupp.single (diff a (expo rev f)) (w*(f.sign : ℤ))).sum fun e v => v • p.coeff e),
    sum_filter]
  refine sum_congr rfl fun f _ => ?_
  rw [diff_eq,Finsupp.sum_single_index (by simp),mul_smul_comm,coeff_smul,coeff_mul_monomial']
  split <;> simp [*,mul_smul]

def left (N H : ℕ) (s : ↥(states H)) : Reader (Fin N) :=
  if h : H ≤ N then
    let f := code s.val ((mem_states_nat.mp s.property).trans h)
    alt false (f.sign : ℤ) (high f)
  else 0

def right (N H : ℕ) (s : ↥(states H)) : Reader (Fin N) :=
  if h : H ≤ N then
    let f := code s.val ((mem_states_nat.mp s.property).trans h)
    alt true 1 (low f)
  else 0

theorem pair (h : H ≤ N) :
    (∀ i, bounded H (left N H i)) ∧ (∀ j, bounded H (right N H j)) ∧
    ∀ i j, read (right N H j) (read (left N H i) (kernel N)) = if i = j then 1 else 0 := by
  simp only [left,right,dite_eq_left h]
  refine ⟨fun i => alt_bound _ _ _ ?_,fun i => alt_bound _ _ _ ?_,fun i j => ?_⟩
  · rw [high_degree]
    exact Nat.add_le_add_left (mem_states_nat.mp i.property) _
  · rw [low_degree]
    exact Nat.add_le_add_left (mem_states_nat.mp i.property) _
  · rw [alt_eval,alt_eval,one_smul,smul_mul_assoc,coeff_smul]
    have v := pivot i.val j.val ((mem_states_nat.mp i.property).trans h)
      ((mem_states_nat.mp j.property).trans h)
    rw [mul_comm _ (C _),coeff_C_mul,mul_comm (delta N ℤ true) _] at v
    rw [v]
    by_cases e : i=j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,smul_eq_mul,← Units.val_mul,Int.units_mul_self]
      rfl
    · simp [e,show i.val ≠ j.val from fun eq => e (Subtype.ext eq)]

end Direct
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end
