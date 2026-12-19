import RH.Prices.Market.RowGrid

/-! Independent verifier for the finite column tests of a source tuple. -/
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Search
open Tensor TensorPrice
variable {I Y K : Type} [Field K] [DecidableEq K]

def eliminate (x : Y → K) (r : Y) (z : Y → K) : Y → K :=
  fun y => z y - z r / x r * x y

/-- Try columns in list order. Each step drops one column. A pivot eliminates
one coordinate from the target and all remaining columns. -/
def check (rows : List Y) (A : I → Y → K) (z : Y → K) : List I → Bool
  | [] => rows.all (fun y => decide (z y = 0))
  | i::l =>
    match rows.find? (fun r => decide (A i r ≠ 0)) with
    | none => check rows A z l
    | some r => check rows (eliminate (A i) r ∘ A) (eliminate (A i) r z) l

omit [DecidableEq K] in
private lemma first [DecidableEq I] (A : I → Y → K) (z : Y → K) (i : I) (s : Finset I)
    (h : i ∉ s) :
    (∃ c : I → K, ∀ y, z y = ∑ j ∈ insert i s, c j * A j y) ↔
    ∃ c : I → K, ∃ d : K, ∀ y, z y = d * A i y + ∑ j ∈ s, c j * A j y := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,c i,fun y => (hc y).trans (Finset.sum_insert h)⟩
  rintro ⟨c,d,hc⟩
  refine ⟨Function.update c i d,fun y => ?_⟩
  rw [Finset.sum_insert h,Function.update_self,hc]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro j hj
  rw [Function.update_of_ne (show j ≠ i from fun e => h (e ▸ hj))]

omit [DecidableEq K] in
private lemma pivot (A : I → Y → K) (z x : Y → K) (r : Y) (s : Finset I) (h : x r ≠ 0) :
    (∃ c : I → K, ∀ y, eliminate x r z y =
      ∑ j ∈ s, c j * eliminate x r (A j) y) ↔
      ∃ c : I → K, ∃ d : K, ∀ y, z y = d * x y + ∑ j ∈ s, c j * A j y := by
  have col (c : I → K) (y : Y) : ∑ j ∈ s, c j * eliminate x r (A j) y =
      (∑ j ∈ s, c j * A j y) - (∑ j ∈ s, c j * A j r) / x r * x y := by
    simp only [eliminate,mul_sub,Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,(z r - ∑ j ∈ s, c j * A j r) / x r,fun y => ?_⟩
    have eq := hc y
    rw [col,eliminate] at eq
    rw [sub_div,sub_mul]
    linear_combination eq
  rintro ⟨c,d,hc⟩
  refine ⟨c,fun y => ?_⟩
  rw [col,eliminate,hc,hc r]
  field_simp
  ring

theorem check_spec [DecidableEq I] (rows : List Y) (full : ∀ y, y ∈ rows)
    (A : I → Y → K) (z : Y → K) (l : List I) (nd : l.Nodup) :
    check rows A z l = true ↔ ∃ c : I → K, ∀ y, z y = ∑ j ∈ l.toFinset, c j * A j y := by
  induction l generalizing A z with
  | nil => simp [check,List.all_eq_true, full]
  | cons i l ih =>
    have h := List.nodup_cons.mp nd
    rw [check,List.toFinset_cons,first A z i l.toFinset (by simpa using h.1)]
    split
    · rename_i miss
      have col : ∀ y, A i y = 0 := by
        intro y
        simpa using (List.find?_eq_none.mp miss y (full y))
      simp [ih A z h.2,col]
    rename_i r yes
    have hr : A i r ≠ 0 := by simpa using List.find?_some yes
    exact (ih _ _ h.2).trans (pivot A z (A i) r l.toFinset hr)

omit [DecidableEq K] in
/-- Any finite enumeration of the rational columns can be used. -/
theorem rational [DecidableEq I] [Fintype I] [NumberField K] [Rows K]
    (rows : List Y) (all : ∀ y, y ∈ rows) (A : I → Y → K) (z : Y → K)
    (cols : List I) (nd : cols.Nodup) (hc : cols.toFinset = Finset.univ) :
    check rows (fun i y => Rows.read K (A i y)) (fun y => Rows.read K (z y)) cols = true ↔
      ∃ c : I → K, ∀ y, z y = ∑ i, c i * A i y := by
  rw [check_spec rows all _ _ cols nd,hc]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun i => (c i : K),fun y => (Rows.read K).injective ?_⟩
    simpa only [map_sum,map_mul,map_ratCast,Rat.cast_id] using hc y
  rintro ⟨c,hc⟩
  exact ⟨fun i => Rows.read K (c i),fun y => by simp only [hc,map_sum,map_mul]⟩

def readColumns {X Y B : Type} [Fintype X] [DecidableEq B] (weights : X → ℚ)
    (tag : X → Y → B) (i : B) (y : Y) : ℚ :=
  ∑ x, if i = tag x y then weights x else 0

private noncomputable def matrix {X S : Type} [Fintype X] [Fintype Y] (L : Layout S X) (v : X → K)
    (M : Layout S Y) (m : ℕ) (i : Counts (L.prod M) m) (y : Fin m → Y) :=
  ∑ x : Fin m → X, tpow v m x * countMask (L.prod M) m i (fun j => (x j,y j))

omit [DecidableEq K] in
theorem covers_test [NumberField K] [Rows K] {X S : Type} [Fintype X] [Fintype Y]
    (L : Layout S X) (v : X → K) (M : Layout S Y) (z : Y → K)
    (m : ℕ) (rows : List (Fin m → Y)) (all : ∀ y, y ∈ rows)
    [DecidableEq (Counts (L.prod M) m)] (cols : List (Counts (L.prod M) m)) (nd : cols.Nodup)
    (hc : cols.toFinset = Finset.univ) :
    let tag (x : Fin m → X) (y : Fin m → Y) : Counts (L.prod M) m :=
      ⟨localTag (L.prod M) m (fun j => (x j,y j)),_,rfl⟩
    check rows (readColumns (Rows.read K ∘ tpow v m) tag) (fun y => Rows.read K (tpow z m y)) cols = true ↔
    PowerBound.covers L v M z m := by
  intro tag
  have col : readColumns (Rows.read K ∘ tpow v m) tag =
      fun i y => Rows.read K (matrix L v M m i y) := by
    funext i y
    rw [readColumns,matrix,map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases eq : i = tag x y
    · simp [countMask,Function.comp_apply,eq,tag]
    have ne : i ≠ ⟨localTag (L.prod M) m (fun j => (x j,y j)),_,rfl⟩ := eq
    simp [countMask,ne,eq]
  rw [col]
  refine (rational rows all (matrix L v M m) (tpow z m) cols nd hc).trans ?_
  unfold PowerBound.covers
  refine exists_congr fun c => forall_congr' fun y => ?_
  simp only [matrix,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  have e : ∀ i (x : Fin m → X),
      c i * (tpow v m x * (countMask (L.prod M) m i (fun j => (x j,y j)) : K)) =
      tpow v m x * (c i * (countMask (L.prod M) m i (fun j => (x j,y j)) : K)) :=
    fun _ _ => mul_left_comm ..
  simp only [e]

-- Read actual zero targets and degenerate and independent columns.
#guard check [false, true] (fun i y : Bool => if i = y then (1:ℚ) else 0)
  (fun y => if y then 7 else -2) [false, true]
#guard !(check [false, true] (fun i y : Bool => if i = y then (1:ℚ) else 0)
  (fun y => if y then 7 else -2) [false])
#guard check [false, true] (fun _ _ : Bool => (0:ℚ)) (fun _ => 0) [false, true]

-- For the two-party tensor E00, the only nonzero input is the all-zero word.
-- The columns are indicators of the number of ones at each party.
def weight (p : Bool × Bool) : ℕ := p.1.toNat + p.2.toNat
def indicators (counts : ℕ × ℕ) (y : (Bool × Bool) × (Bool × Bool)) : ℚ :=
  if (weight y.1, weight y.2) = counts then 1 else 0

def words := [false, true].product [false, true]
def two := words.product words
def ident (y : (Bool × Bool) × (Bool × Bool)) : ℚ := if y.1 = y.2 then 1 else 0

#guard !(check two indicators ident ((List.range 3).product (List.range 3)))
#guard check words (fun j y => if y = j then (1:ℚ) else 0)
  (fun y => if y.1 = y.2 then 1 else 0) words

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Search

open OAI.NumberTheory.Transcendence
open Tensor Schanuel TensorPrice TensorHeight
open Multiplicative
namespace HeightAudit
variable {n k : ℕ}

/-- Each candidate uses at most the block length and reserve of the former
largest degree. No claim of literal inclusion is made for different powers. -/
lemma smaller (hn : 0 < n) (hk : 0 < k) {d e : ℕ} (le : d ≤ e) :
    longer d hn hk ≤ longer e hn hk ∧
      (longer d hn hk-1)*d ≤ (longer e hn hk-1)*e := by
  have test := longer.spec e hn hk
  have hit : longer d hn hk ≤ longer e hn hk := by
    apply (firstPower_le hn).mpr
    rw [mul_one]
    exact ⟨test.1,(Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right _ le)).trans test.2⟩
  exact ⟨hit,Nat.mul_le_mul (Nat.sub_le_sub_right hit _) le⟩

lemma reserve {I : Type} [Fintype I] (n : I → ℕ) (pos : ∀ i, 0 < n i)
    (hk : 0 < k) (d e : I → ℕ) (le : ∀ i, d i ≤ e i) :
    (∑ i, (longer (d i) (pos i) hk - 1) * d i) ≤
    (∑ i, (longer (e i) (pos i) hk - 1) * e i) :=
  Finset.sum_le_sum fun i _ => (smaller (pos i) hk (le i)).2

#print axioms HeightAudit.reserve
#print axioms TensorHeight.Search.covers_test
#print axioms TensorHeight.PowerBound.explicit_restriction
#print axioms TensorHeight.Spool.first_table
#print axioms FiniteStock.accepted
#print axioms FiniteStock.of_grid

end HeightAudit
