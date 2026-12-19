module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.RowDigits

public import RH.Tensor.Layout.Restrictions
public import Mathlib.Data.Rat.Cast.Order
public import RH.Tensor.Cost.Sums
import Mathlib.Data.Nat.Log

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor

variable {S X Y : Type} [Fintype X] [Fintype Y]

/-- Each call returns the coefficients and signs as well as their
energy estimates. -/
structure SignRows {I : Type} [Fintype I] (L : Layout S X)
    (n : ℕ) (f : I → X → ℚ) (ρ : I → ℚ) (target : X → ℤ) where
  c : Fin n → ℤ
  d : Fin n → X → ℤ
  sum : ∀ x, ∑ j, c j * d j x = target x
  paid : ∀ j, L.Pure (d j) ∧ (∀ x, |d j x| ≤ 1) ∧
    ∑ i, ρ i * (∑ x, d j x * f i x) ^ 2 ≤ ∑ i, ∑ x, ρ i * f i x ^ 2

def SignExpansion (L : Layout S X) (n : ℕ) :=
  ∀ (I : Type) [Fintype I] (f : I → X → ℚ) (ρ : I → ℚ), (∀ i, 0 ≤ ρ i) →
    SignRows L n f ρ (fun _ => 1)

variable {I : Type} [Fintype I]

def tint_atom (s : S) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f ρ pos
  have hw : ∑ _x : X, |(1:ℤ)| < (2:ℤ)^n := by
    simp only [abs_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  obtain ⟨d,terms,energy⟩ := rowDigits Finset.univ.toList Finset.univ.nodup_toList
    Finset.univ.toList_toFinset f ρ pos n (fun _ => 1) hw
  exact ⟨fun j => 2^j.val,d,terms,fun j => ⟨(Layout.at_atom s _).pure,energy j⟩⟩

variable {L : Layout S X} {M : Layout S Y}

/-- Sequential tinting. -/
def SignExpansion.prod {a b} (h : SignExpansion L a) (k : SignExpansion M b) :
    SignExpansion (L.prod M) (b * a) := by
  intro I _ f ρ pos
  obtain ⟨c, d, hc, hd⟩ := k (I × X) (fun z y => f z.1 (z.2, y)) (fun z => ρ z.1) (fun z => pos z.1)
  let g (j) (i) (x) := ∑ y, d j y * f i (x, y)
  let u (j) := (h I (g j) ρ pos).c
  let v (j) := (h I (g j) ρ pos).d
  have hu (j) := (h I (g j) ρ pos).sum
  have hv (j) := (h I (g j) ρ pos).paid
  let C (p : Fin b × Fin a) := c p.1 * u p.1 p.2
  let D (p : Fin b × Fin a) := tmul (v p.1 p.2) (d p.1)
  let e := finProdFinEquiv (m := b) (n := a)
  refine ⟨(fun j => C (e.symm j)), (fun j => D (e.symm j)), ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have row (m n) : C (m, n) * D (m, n) (x, y) =
        (c m * d m y) * (u m n * v m n x) := by
      unfold C D tmul
      ring
    simp_rw [row, ← Finset.mul_sum]
    have line (j) (x) : ∑ m, u j m * v j m x = 1 := hu j x
    simp_rw [line, mul_one]
    exact hc y
  · intro j
    rcases e.symm j with ⟨m, n⟩
    refine ⟨(hv m n).1.tmul (hd m).1, ?_, ?_⟩
    · rintro ⟨x,y⟩
      rw [show D (m,n) (x,y) = v m n x*d m y by rfl,abs_mul]
      simpa using mul_le_mul ((hv m n).2.1 x) ((hd m).2.1 y) (abs_nonneg _) (by norm_num)
    have row (i) : ∑ z, D (m, n) z * f i z = ∑ x, v m n x * g m i x := by
      rw [Fintype.sum_prod_type]
      simp [D, g, Int.cast_mul, mul_assoc, Finset.mul_sum]
    simp_rw [row, Fintype.sum_prod_type]
    refine (hv m n).2.2.trans ?_
    simpa only [Fintype.sum_prod_type] using (hd m).2.2

def SignExpansion.pull {b} (k : SignExpansion M b) (e : X ≃ Y) (he : L.Local M e) :
    SignExpansion L b := by
  intro I _ f ρ pos
  obtain ⟨c, d, hc, hd⟩ := k I (fun i y => f i (e.symm y)) ρ pos
  refine ⟨c, fun j x => d j (e x), fun x => hc _, fun j => ⟨(hd j).1.pull he,fun x => (hd j).2.1 _, ?_⟩⟩
  simpa only [← e.sum_comp, Equiv.symm_apply_apply] using (hd j).2.2

def tint_subsingleton [Subsingleton X] : SignExpansion L 1 := by
  intro I _ f ρ _
  refine ⟨fun _ => 1, fun _ _ => 1, by simp, fun j => ⟨L.pure_const _,by simp, ?_⟩⟩
  rcases isEmpty_or_nonempty X with _|_
  · simp
  · let : Unique X := {default := Classical.ofNonempty, uniq := fun _ => Subsingleton.elim ..}
    simp

def tint_pi {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
    (D : ∀ i, Layout S (A i)) {b : I → ℕ} (h : ∀ i, SignExpansion (D i) (b i)) :
    SignExpansion (Layout.pi D) (∏ i, b i) := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [Fintype.prod_empty]
    exact tint_subsingleton
  | succ n ih =>
    let i := (Finset.univ : Finset I).toList.get ⟨0,by simp [hn]⟩
    have hc : Fintype.card {j // j ≠ i} = n := by
      change Fintype.card {j // ¬ j = i} = n
      rw [Fintype.card_subtype_compl, hn]
      simp
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_comm]
    apply ((h i).prod (ih (fun j : {j // j ≠ i} => D j.val) (b:=fun j => b j.val) (fun j => h _) hc)).pull
      (Equiv.piSplitAt i A)
    exact fun _ _ _ e => ⟨e i, fun j => e j.val⟩

/-- Sum the local alphabet sizes over nonconstant sites. -/
def maskDegree {A : Type} [Finite A] (D : Layout S A) : ℕ :=
  ∑ s : D.finite_supp.toFinset, Nat.card (D.Leg s)

def localTag (D : Layout S X) (n : ℕ) (z : Fin n → X) (i : D.finite_supp.toFinset) :=
  wordType (D.coord i ∘ z)

abbrev Counts (D : Layout S X) (n : ℕ) := ↥(Set.range (localTag D n))

instance (D : Layout S X) (n : ℕ) : Fintype (Counts D n) :=
  (Set.finite_range (localTag D n)).fintype

def countMask (D : Layout S X) (n : ℕ) (b : Counts D n) (z : Fin n → X) : ℤ := by
  classical
  exact if b = ⟨localTag D n z,z,rfl⟩ then 1 else 0

/-- The list of local count classes depends only on the layout.
Each class is pure, and the same indicators work over every field. -/
theorem local_masks (D : Layout S X) (n : ℕ) :
    Fintype.card (Counts D n) ≤ (n+1) ^ maskDegree D ∧
    (∀ b, (D.pow n).Pure (countMask D n b)) ∧
    (∀ i z, countMask D n i z = 0 ∨ countMask D n i z = 1) ∧
    ∀ (E : Type) [Field E], ∀ k : X → E, D.Pure k → ∃ c : Counts D n → E,
      ∀ z, tpow k n z = ∑ b, c b * countMask D n b z := by
  classical
  let s := D.finite_supp.toFinset
  let tag := localTag D n
  let B := Counts D n
  let rep (b : B) := b.property.choose
  have spec (b : B) : tag (rep b) = b.val := b.property.choose_spec
  let hit (z : Fin n → X) : B := ⟨tag z,z,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · let (i : s) := Fintype.ofFinite (D.Leg i)
    have b := Fintype.card_le_of_injective (fun j : B => j.val) Subtype.val_injective
    simpa [B, maskDegree, s, Fintype.card_pi, Fintype.card_fun, Nat.card_eq_fintype_card,
      Finset.prod_pow_eq_pow_sum] using b
  · intro b
    let gate (i : s) (z : Fin n → X) : ℤ := if b.val i = tag z i then 1 else 0
    refine (Layout.pure_prod (s := Finset.univ) (T := gate) ?_).congr ?_
    · intro i _
      apply Layout.At.pure (s := i.val)
      intro x y h
      have ht : tag x i = tag y i := congrArg wordType
        (funext fun j => (D.coord_eq_iff i.val _ _).mpr (h j))
      simp [gate, ht]
    intro z
    unfold countMask
    split
    · next h => subst b; simp [gate,tag]
    · next h =>
      have : ¬∀ i, b.val i = tag z i := fun e => h (Subtype.ext (funext e))
      obtain ⟨i,hi⟩ := not_forall.mp this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  · intro i z; unfold countMask; split <;> simp
  intro E _ k hk
  refine ⟨fun b => tpow k n (rep b), fun z => ?_⟩
  rw [Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
    intro b _ hb; simp [countMask,show b ≠ ⟨localTag D n z,z,rfl⟩ from hb])]
  simp only [countMask,hit,tag,ite_true,Int.cast_one,mul_one]
  obtain ⟨r,f,hf,he⟩ := hk.factor s (by simp [s])
  simp only [tpow_apply,he,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ) (t := s)]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨e,h⟩ := perm_of_wordType_eq (congrFun (spec (hit z)) ⟨i,hi⟩)
  exact (Fintype.prod_equiv e.symm _ _ fun j =>
    hf i _ _ ((D.coord_eq_iff i ..).mp (by simpa [hit,Function.comp_apply] using h (e.symm j))))

variable {K : Type} [Field K]

/-- A kernel uses a single local count class and a sign on the source.
Only the signs returned by the weighted comparisons enter the inventory. -/
abbrev SourceSign (L : Layout S X) (n : ℕ) :=
  {d : (Fin n → X) → ℤ // (L.pow n).Pure d ∧ ∀ x, |d x| ≤ 1}

abbrev MaskedSign (L : Layout S X) (M : Layout S Y) (n : ℕ) :=
  Counts (L.prod M) n × SourceSign L n

def kernel (L : Layout S X) (M : Layout S Y) (n : ℕ) (d : MaskedSign L M n)
    (z : (Fin n → X) × (Fin n → Y)) : ℤ :=
  d.2.val z.1 * countMask (L.prod M) n d.1 (fun j => (z.1 j, z.2 j))

lemma kernel_pure (n : ℕ) (d : MaskedSign L M n) :
    ((L.pow n).prod (M.pow n)).Pure (kernel L M n d) :=
  (d.2.property.1.pull ((L.pow n).local_fst (M.pow n))).mul
    (((local_masks (L.prod M) n).2.1 d.1).pull (fun _ _ _ e j => ⟨e.1 j, e.2 j⟩))

variable [Fintype S]

/-- Each leg needs only the bits of its own local alphabet. -/
def legRate (L : Layout S X) (s : S) := Nat.clog 2 (Nat.card (L.Leg s))

def word_signs [Nonempty X] (L : Layout S X) (n : ℕ) :
    SignExpansion (L.pow n) (∏ i : S, (1 + n * legRate L i)) := by
  classical
  let D := L.pow n
  let (i : S) := Fintype.ofFinite (D.Leg i)
  have cap (s : S) : Fintype.card (D.Leg s) < 2 ^ (1 + n * legRate L s) := by
    let := Fintype.ofFinite (L.Leg s)
    let f (i : D.Leg s) (j : Fin n) := L.coord s (i.out j)
    have inj : Function.Injective f := by
      intro i k eq
      have same : D.rel s i.out k.out := fun j => (L.coord_eq_iff _ _ _).mp (congrFun eq j)
      simpa only [D.coord_out] using (D.coord_eq_iff s _ _).mpr same
    apply lt_of_le_of_lt (Fintype.card_le_of_injective _ inj)
    rw [Fintype.card_fun, Fintype.card_fin,legRate,Nat.card_eq_fintype_card]
    refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) _) _) ?_
    rw [← pow_mul, Nat.mul_comm _ n, Nat.add_comm 1]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact (tint_pi _ (fun i => tint_atom i _ (cap i))).pull D.legEquiv D.local_legEquiv

/-- The reciprocal total square of a row. Zero rows have weight zero. -/
def rowWeight (w : X → ℚ) : ℚ := (∑ x, w x ^ 2)⁻¹

lemma rowWeight_nonneg (w : X → ℚ) : 0 ≤ rowWeight w :=
  inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma weighted_cost (u : X → ℚ) (d : X × Y → ℤ) {b : ℚ}
    (h : ∑ y, rowWeight u * (∑ x, u x * d (x,y)) ^ 2 ≤ b) :
    ∑ y, (∑ x, u x * d (x,y)) ^ 2 ≤ b * ∑ x, u x ^ 2 := by
  have hn : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with eq|pos
  · have hz (x : X) : u x = 0 := by
      have e := Finset.single_le_sum (f := fun x => u x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
      nlinarith
    simp [hz]
  rw [← Finset.mul_sum,rowWeight] at h
  rw [mul_comm b]
  exact (inv_mul_le_iff₀ pos).mp h

abbrev SignIndex (L : Layout S X) (M : Layout S Y) (n : ℕ) :=
  Counts (L.prod M) n × Fin (∏ i : S, (1 + n * legRate L i))

def maskedRow (L : Layout S X) (M : Layout S Y) (n : ℕ)
    (w : I → (Fin n → X) → ℚ) (b : Counts (L.prod M) n)
    (z : I × (Fin n → Y)) (x : Fin n → X) : ℚ :=
  w z.1 x * countMask (L.prod M) n b (fun j => (x j,z.2 j))

/-- At each pair of words exactly one class is active. All classes can
therefore share one run of the sign recursion at the same energy cost. -/
def groupedSigns [Nonempty X] (L : Layout S X) (M : Layout S Y) (n : ℕ)
    (w : I → (Fin n → X) → ℚ) :=
  word_signs L n (Counts (L.prod M) n × I × (Fin n → Y))
    (fun z => maskedRow L M n w z.1 z.2) (fun z => rowWeight (w z.2.1))
    (fun _ => rowWeight_nonneg _)

def selectedSign [Nonempty X] (L : Layout S X) (M : Layout S Y) (n : ℕ)
    (w : I → (Fin n → X) → ℚ) (j : SignIndex L M n) : MaskedSign L M n :=
  let r := groupedSigns L M n w
  ⟨j.1,r.d j.2,(r.paid j.2).1,(r.paid j.2).2.1⟩

/-- Each column indexed by the local counts admits the same sign
decomposition. This bound is independent of the linear system's solution. -/
theorem benign_explicit [Nonempty X] (K : Type) [Field K] (L : Layout S X) (M : Layout S Y)
    (n : ℕ) (w : I → (Fin n → X) → ℚ) :
    let D (a : SignIndex L M n) := kernel L M n (selectedSign L M n w a)
    (∀ r : Counts (L.prod M) n → K, ∃ c : SignIndex L M n → K,
      ∀ x y, (∑ b, r b * countMask (L.prod M) n b (fun j => (x j,y j))) =
        ∑ b, c b * D b (x, y)) ∧
    ∀ b i, ∑ y, (∑ x, w i x * D b (x,y)) ^ 2 ≤
      ↑(Fintype.card (Fin n → Y)) * (Fintype.card I : ℚ) * ∑ x, w i x ^ 2 := by
  intro D
  let rows := groupedSigns L M n w
  constructor
  · intro r
    refine ⟨fun a => r a.1 * rows.c a.2, fun x y => ?_⟩
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have one : (1 : K) = ↑(∑ t, rows.c t * rows.d t x) := by
      rw [rows.sum, Int.cast_one]
    rw [← mul_one (r b), one, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [D, kernel, selectedSign, rows, Int.cast_mul, mul_assoc]
  · intro a i
    apply weighted_cost
    let B := Counts (L.prod M) n
    let U := I × (Fin n → Y)
    let g := maskedRow L M n w
    let ρ (z : U) := rowWeight (w z.1)
    have cap (z : U) : ∑ b : B, ∑ x, ρ z * g b z x ^ 2 ≤ 1 := by
      have exact_energy (x : Fin n → X) :
          ∑ b : B, ρ z * g b z x ^ 2 = ρ z * w z.1 x ^ 2 := by
        let xy := fun j => (x j,z.2 j)
        let hit : B := ⟨localTag (L.prod M) n xy,xy,rfl⟩
        rw [Finset.sum_eq_single_of_mem hit (Finset.mem_univ _) (by
          intro b _ hb
          simp [g,maskedRow,countMask,show b ≠ ⟨localTag (L.prod M) n xy,xy,rfl⟩ from hb,xy])]
        simp [g,maskedRow,countMask,hit,xy]
      rw [Finset.sum_comm]
      simp_rw [exact_energy]
      rw [← Finset.mul_sum]
      unfold ρ rowWeight
      by_cases zero : ∑ x, w z.1 x ^ 2 = 0
      · simp [zero]
      exact (inv_mul_cancel₀ zero).le
    let E (b : B) (z : U) := ρ z * (∑ x, rows.d a.2 x * g b z x)^2
    have paid : ∑ b : B, ∑ z : U, E b z ≤ ∑ _ : U, (1:ℚ) := by
      have h := (rows.paid a.2).2.2
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
      apply h.trans
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun z _ => cap z
    have part : ∑ z : U, E a.1 z ≤ ∑ _ : U, (1:ℚ) :=
      (Finset.single_le_sum (f := fun b => ∑ z, E b z) (fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (rowWeight_nonneg _) (sq_nonneg _))
        (Finset.mem_univ a.1)).trans paid
    unfold U at part
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,mul_one,
      Nat.cast_mul,mul_comm,Fintype.sum_prod_type] at part
    refine (Finset.single_le_sum (f:=fun j => ∑ y, rowWeight (w j) *
      (∑ x, w j x * D a (x,y))^2)
      (fun j _ => Finset.sum_nonneg fun _ _ => mul_nonneg (rowWeight_nonneg _) (sq_nonneg _))
      (Finset.mem_univ i)).trans ?_
    have act (j y x) : w j x * D a (x, y) =
        rows.d a.2 x * maskedRow L M n w a.1 (j,y) x := by
      simp only [D,kernel,selectedSign,rows,maskedRow,Int.cast_mul]; ring
    simp_rw [act]
    exact part

theorem index_size (L : Layout S X) (M : Layout S Y) (n : ℕ) :
    Fintype.card (SignIndex L M n) ≤
      (n+1)^maskDegree (L.prod M) * (∏ i : S, (1+n*legRate L i)) := by
  simp only [SignIndex,Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (local_masks (L.prod M) n).1

theorem benign_power (L : Layout S X) (M : Layout S Y) (n : ℕ) :
    Fintype.card (SignIndex L M n) ≤
      (n + 1) ^ (maskDegree (L.prod M) + (∑ i : S, legRate L i)) := by
  refine (index_size L M n).trans ?_
  rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod (s := Finset.univ)
  intro i _
  rw [add_comm n 1, mul_comm n]
  exact_mod_cast one_add_mul_le_pow (a := (n : ℤ)) (by omega) (legRate L i)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
