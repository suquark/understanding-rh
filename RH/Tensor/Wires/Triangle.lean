module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Sum
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import RH.Tensor.Wires.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
@[expose] public noncomputable section
namespace TriangleLayer
variable {K S : Type} [Field K] {n d : ℕ}

abbrev Pair (n d : ℕ) := (Fin n → Fin d) × (Fin n → Fin d)
abbrev Side (n d : ℕ) := Fin n → Fin (2*d)

def weight (x : Pair n d) : ℤ := ∑ i, ((x.1 i).val-(x.2 i).val:ℤ)^2

lemma nonneg (x : Pair n d) : 0 ≤ weight x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma below (hn : 0 < n) (hd : n ≤ d) (x : Pair n d) :
    (weight x).toNat < d ^ 3 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h : weight x < ∑ _ : Fin n, (d:ℤ)^2 := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    have hx := (x.1 i).isLt
    have hy := (x.2 i).isLt
    apply sq_lt_sq' <;> omega
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have g : (n:ℤ) * d^2 ≤ (d:ℤ)^3 := by rw [show (d:ℤ)^3 = d * d^2 by ring]; gcongr
  exact_mod_cast (show ((weight x).toNat:ℤ) < d^3 by rw [Int.toNat_of_nonneg (nonneg x)];exact h.trans_le g)

theorem large (hn : 3 ≤ n) (hd : n ≤ d) :
    ∃ s : Finset (Pair n d), d^(2*n-3) ≤ s.card ∧ ∀ x ∈ s, ∀ y ∈ s, weight x = weight y := by
  have : NeZero (d^3) := ⟨pow_ne_zero _ (by omega)⟩
  let f (x : Pair n d) : Fin (d^3) := ⟨_,below (by omega) hd x⟩
  have count : Fintype.card (Fin (d^3)) * d^(2*n-3) ≤ Fintype.card (Pair n d) := by
    simp only [Pair,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
    rw [show 3 + (2*n-3) = n+n by omega]
  obtain ⟨k,h⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f count
  refine ⟨_,h,?_⟩
  intro x hx y hy
  have e : (weight x).toNat = (weight y).toNat := congrArg Fin.val
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  exact (Int.toNat_of_nonneg (nonneg x)).symm.trans ((congrArg Nat.cast e).trans
    (Int.toNat_of_nonneg (nonneg y)))

lemma unique {x y z : Pair n d}
    (e : weight x = weight y) (h : weight x = weight z)
    (a : y.2 = x.2) (b : z.1 = x.1)
    (c : ∀ i, (y.1 i).val + (y.2 i).val = (z.1 i).val + (z.2 i).val) :
    y = x ∧ z = x := by
  let gap (i : Fin n) : ℤ := (y.1 i).val - (x.1 i).val
  have total : weight y + weight z = weight x + weight x + ∑ i, 2 * gap i ^ 2 := by
    unfold weight
    simp only [← Finset.sum_add_distrib,a,b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have line : (z.2 i).val = (x.2 i).val + gap i := by
      have q := c i
      rw [a,b] at q
      unfold gap
      omega
    rw [line]
    unfold gap
    ring
  have zero : ∑ i, 2 * gap i ^ 2 = 0 := by linarith
  have each := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (by positivity : 0 ≤ 2 * gap i ^ 2))).mp zero
  have fix (i : Fin n) : y.1 i = x.1 i := by
    have nul := each i (Finset.mem_univ _)
    have k : gap i = 0 := by nlinarith
    unfold gap at k
    exact Fin.ext (by omega)
  have ident : y.1 = x.1 := funext fix
  refine ⟨Prod.ext ident a,Prod.ext b (funext fun i => Fin.ext ?_)⟩
  have q := c i
  rw [ident,a,b] at q
  omega


/-- On the triangle, each vertex keeps a pair of labels in a fixed layer.
Agreement of the two local names of each edge then forces one common label. -/
theorem pull {s : Finset (Pair n d)}
    (fixed : ∀ x ∈ s, ∀ y ∈ s, weight x = weight y) (a : Fin 3 → S) :
    let W := Side n d
    ((Raw.edge K (a 0) (a 1) W).obj * (Raw.edge K (a 1) (a 2) W).obj *
      (Raw.edge K (a 2) (a 0) W).obj).Res (Raw.label K a s).obj := by
  intro W
  rw [← Raw.prod_obj, ← Raw.prod_obj, Obj.res_obj]
  let V := ↥s
  let b (i : V) : W := fun j => ⟨(i.val.1 j).val,by have := (i.val.1 j).isLt; omega⟩
  let c (i : V) : W := fun j => ⟨(i.val.2 j).val,by have := (i.val.2 j).isLt; omega⟩
  let sum (i : V) : W := fun j => ⟨(i.val.1 j).val + (i.val.2 j).val,by
    have := (i.val.1 j).isLt; have := (i.val.2 j).isLt; omega⟩
  let u := ((Raw.edge K (a 0) (a 1) W).prod (Raw.edge K (a 1) (a 2) W)).prod
    (Raw.edge K (a 2) (a 0) W)
  change u.lay.Res u.val (Layout.shared a V) (shared _ _ _)
  let f (x : Fin 3 → V) : u.X := (((b (x 0),b (x 1)),(c (x 1),c (x 2))),sum (x 2),sum (x 0))
  have valid (x : Fin 3 → V) :
      (b (x 0) = b (x 1) ∧ c (x 1) = c (x 2) ∧ sum (x 2) = sum (x 0)) ↔
      ∀ i j, x i = x j := by
    refine ⟨?_,fun h => ⟨congrArg _ (h ..), congrArg _ (h ..), congrArg _ (h ..)⟩⟩
    rintro ⟨e₀,e₁,e₂⟩
    have same (i j : Fin 3) := fixed _ (x i).property _ (x j).property
    have A : (x 2).val.2 = (x 1).val.2 := funext fun i =>
      Fin.ext (congrArg (@Fin.val (2*d)) (congrFun e₁.symm i))
    have B : (x 0).val.1 = (x 1).val.1 := funext fun i =>
      Fin.ext (congrArg (@Fin.val (2*d)) (congrFun e₀ i))
    have h := unique (same 1 2) (same 1 0) A B (fun i => congrArg (@Fin.val (2*d)) (congrFun e₂ i))
    have eq (i : Fin 3) : x i = x 1 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · exact Subtype.ext h.2
      · rfl
      · exact Subtype.ext h.1
    exact fun i j => (eq i).trans (eq j).symm
  have eq : shared (Fin 3) V K = fun x => u.val (f x) := by
    funext x
    change _ = wire W K (b (x 0),b (x 1)) * wire W K (c (x 1),c (x 2)) *
      wire W K (sum (x 2),sum (x 0))
    simp only [wire, ite_mul, one_mul, zero_mul, ← ite_and, and_assoc, valid, shared]
    split_ifs <;> rfl
  rw [eq]
  refine Layout.res_pull _ (fun _ _ _ h => ?_)
  exact ⟨⟨⟨fun e => congrArg b (h 0 e), fun e => congrArg b (h 1 e)⟩,
    fun e => congrArg c (h 1 e), fun e => congrArg c (h 2 e)⟩,
    fun e => congrArg sum (h 2 e), fun e => congrArg sum (h 0 e)⟩


section
variable (K) (a : Fin 3 → S) (X : Type) [Finite X] [Nonempty X]

/-- Three strings of length n(n+1) on the edges give n(2n−3)
shared letters by coordinate restriction. -/
theorem block (hn : 3 ≤ n) :
    let e (i j : Fin 3) := (Raw.edge K (a i) (a j) X).obj
    let r := (n+1)*n
    (e 0 1 ^ r * e 1 2 ^ r * e 2 0 ^ r).Res ((Raw.label K a X).obj ^ (n*(2*n-3))) := by
  intro e r
  let := Fintype.ofFinite X
  let m := Fintype.card X
  rw [Raw.label_pow]
  by_cases small : m ≤ 1
  · have : Subsingleton X := ⟨Fintype.card_le_one_iff.mp small⟩
    have nz (i j) : e i j ≠ 0 := Raw.edge_ne _ _ _ _
    apply Obj.Res.pure (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (nz _ _))
      (pow_ne_zero _ (nz _ _))) (pow_ne_zero _ (nz _ _)))
    exact ((Layout.shared a (Fin (n*(2*n-3)) → X)).pure_const (1 : K)).congr fun x =>
      by simp [shared]; exact fun _ _ => Subsingleton.elim _ _
  have hm : 2 ≤ m := by omega
  let d := m ^ n
  have hd : n ≤ d := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm n)
  obtain ⟨s, size, fixed⟩ := large hn hd
  have supply : Fintype.card (Side n d) ≤ Fintype.card (Fin r → X) := by
    simp only [Side,Fintype.card_fun,Fintype.card_fin]
    change (2*d)^n ≤ m^((n+1)*n)
    rw [pow_mul,pow_succ']
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hm) _
  have room : Fintype.card (Fin (n*(2*n-3)) → X) ≤ Fintype.card s := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul]
    exact size
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le supply
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le room
  have cut (u v : Fin 3) : (e u v^r).Res (Raw.edge K (a u) (a v) (Side n d)).obj := by
    unfold e
    rw [Raw.edge_pow,Raw.edge_label,Raw.edge_label]
    exact Raw.label_inj _ _ i
  exact (((cut 0 1).mul (cut 1 2)).mul (cut 2 0)).trans
    ((pull fixed a).trans (Raw.label_inj _ _ j))

end
open Filter

variable {G : Filter (Obj K S → ℝ)}

lemma cost
    (res : ∀ {x y : Obj K S}, x.Res y → ∀ᶠ p in G, p y ≤ p x)
    (mul : ∀ {x y : Obj K S}, x ≠ 0 → y ≠ 0 → ∀ᶠ p in G, p (x*y) = p x + p y)
    (power : ∀ {x : Obj K S}, x ≠ 0 → ∀ i : ℕ, ∀ᶠ p in G, p (x^i) = (i:ℝ) * p x)
    (a : Fin 3 → S) (X : Type) [Finite X] [Nonempty X] (hn : 3 ≤ n) :
    let e (i j : Fin 3) := (Raw.edge K (a i) (a j) X).obj
    ∀ᶠ p in G, (2*(n:ℝ)-3)*p (Raw.label K a X).obj ≤
      ((n:ℝ)+1)*(p (e 0 1)+p (e 1 2)+p (e 2 0)) := by
  intro e
  let r := (n+1)*n
  have edge (i j) : e i j ≠ 0 := Raw.edge_ne _ _ _ _
  have nz (i j) : e i j ^ r ≠ 0 := pow_ne_zero r (edge _ _)
  filter_upwards [res (block K a X hn),mul (nz 0 1) (nz 1 2),
    mul (mul_ne_zero (nz 0 1) (nz 1 2)) (nz 2 0),
    power (Raw.label_ne K a X) (n*(2*n-3)),
    power (edge 0 1) r,power (edge 1 2) r,power (edge 2 0) r]
    with p k l h u a₀ a₁ a₂
  change p _ ≤ p (e 0 1 ^ r * e 1 2 ^ r * e 2 0 ^ r) at k
  rw [h,l,u,a₀,a₁,a₂,Nat.cast_mul,Nat.cast_sub (by omega)] at k
  unfold r at k
  push_cast at k
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
  linarith only [k]

end TriangleLayer
