module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Edges.Defs
public import RH.Tensor.Cost.Price
public import Mathlib.Data.Int.Interval
public import RH.Tensor.Comparison.Codes
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import RH.Tensor.Comparison.DirectRow
public import RH.Tensor.Cost.Labels
public import RH.Geometry.Grid.Geodesic
import Mathlib.Data.Int.NatAbs

/-!
# A four-point price directly from the diagonal obstruction

Zero-one contractions count assignments. Pull back bounded forms at each
crossing before doing the division on the final list of boundary tables. The integer search tests complete blocks
at the requested stride.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor Tensor.WireGeometry Diagonal Crossing Filter
open scoped Classical Pointwise

namespace Square

variable {K : Type} [Field K]

lemma live : Live (stock K) :=
  ⟨(horiz K 1).obj, .inl rfl, mul_ne_zero (Raw.edge_ne _ _ _ _) (Raw.edge_ne _ _ _ _)⟩

variable {n D R : ℕ}

def Y (x : I n) : ℤ := if x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 then 1 else 0

lemma Y_cast (x : I n) : (Y x : K) = (cross K n).val x := by
  change _ = wire _ K x.1 * wire _ K x.2
  by_cases a : x.1.1=x.1.2 <;> by_cases b : x.2.1=x.2.2 <;> simp [wire,Y,a,b]

lemma cardI (n) : (Fintype.card (I n) : ℝ) = 2 ^ (4*n) := by
  change (Fintype.card ((Label n × Label n) × Label n × Label n) : ℝ) = _
  simp only [Fintype.card_prod, Label, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm 4,pow_mul]
  ring

/-- The sole information about the candidate contractions that we need from
    the asymptotic order. All subsequent estimates are finite. -/
def Test (D R n : ℕ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → Term n), m ≤ 2^(n/D) ∧ (∀ i, Patch.EntryBits (t i) 0) ∧
    ∀ f : I n → ℤ, (∀ i, |(f i : ℝ)| ≤ 2^((R+R+8)*n)) →
      (∀ j, f ⬝ᵥ row (t j) = 0) → f ⬝ᵥ Y = 0

lemma test_of_words [CharZero K] (R : ℕ) (hD : 0 < D) (div : D ∣ n)
    (tk : DualBound (images (stock K) n) (((↑(R+R+8:ℕ)):ℝ)*n)
      (1/(D:ℝ)*n) ((cross K 1).obj^n)) : Test D R n := by
  obtain ⟨W,card,mem,test⟩ := tk (I n) (cross K n).lay (cross K n).val
    (pair_pow K (a := 0) (b := 2) (c := 1) (d := 3) (w := n)).symm
  choose t ht he using (fun w : W => word_row w (mem _ w.2))
  let e : Fin W.card ≃ W := W.equivFin.symm
  refine ⟨W.card,t ∘ e,?_,fun j => ht (e j),?_⟩
  · have eq : 1 / (D:ℝ) * n = ↑(n/D) := by
      rw [one_div,inv_mul_eq_div, Nat.cast_div div (by positivity : (D:ℝ) ≠ 0)]
    rw [eq,Real.rpow_natCast] at card
    exact_mod_cast card
  · intro f hf zero
    have short (i) : ShortEntry ((↑(R+R+8:ℕ):ℝ)*n) ((f i : ℤ) : K) := by
      apply ShortEntry.int
      simpa only [← Nat.cast_mul,Real.rpow_natCast] using (hf i)
    have pass := test (fun i => (f i : K)) short (by
      intro w hw
      let v : W := ⟨w,hw⟩
      have hh := zero (e.symm v)
      rw [Function.comp_apply, e.apply_symm_apply] at hh
      change ∑ i, (f i : K) * v.val i = 0
      simp_rw [← he v]
      unfold dotProduct at hh
      exact_mod_cast hh)
    rw [← show (fun i => (Y i : K)) = (cross K n).val from funext Y_cast] at pass
    beta_reduce at pass
    unfold dotProduct
    exact_mod_cast pass

lemma card_corner (n : ℕ) : Fintype.card (I n) = 2^(4*n) := by exact_mod_cast cardI n

/-- Keep the integer test unchanged. Digits are recorded only after
straightening, on the list of terminal tables. -/
lemma layer_of_test (ok : Test D R n)
    (cost : (R+R+15)*n + 1 ≤ 2^(n/D)) : Patch.Layer D R n := by
  obtain ⟨m,t,card,bits,test⟩ := ok
  refine ⟨m,t,card,cost,bits,fun f hf => ?_⟩
  exact test f (fun i => by exact_mod_cast hf i)

/-- Choose the block size first. The failed test has a whole number of
blocks, beyond any requested lower bound on their count. -/
def Failures (D R : ℕ) : Prop :=
  ∀ step : ℕ, 0 < step → ∀ start : ℕ, ∃ a, start ≤ a ∧ ¬ Test D R (D*step*a)

/-- An internal wire has two widths with sum at most n. -/
abbrev Width (n : ℕ) := {p : Fin (n+1) × Fin (n+1) // p.1.val + p.2.val ≤ n}
abbrev Digit (b : ℕ) := ↥(Finset.Icc (-(2^b : ℤ)) (2^b))
abbrev Table3 (n : ℕ) (p : Width n) :=
  Label n → Label p.val.1.val → Label p.val.2.val → Digit 0
abbrev RowCode (n : ℕ) :=
  Σ p : Width n, Table3 n p × Table3 n p × Table3 n p × Table3 n p

/-- Recover the four signed tables in their prescribed order. -/
def decode (q : RowCode n) : Term n :=
  ⟨q.1.val.1.val,q.1.val.2.val,q.1.property,
   fun x i j => (q.2.1 x i j).val,fun x i j => (q.2.2.1 x i j).val,
   fun x i j => (q.2.2.2.1 x i j).val,fun x i j => (q.2.2.2.2 x i j).val⟩

theorem decode_ok (q : RowCode n) : Patch.EntryBits (decode q) 0 := by
  have small (x : Digit 0) : |x.val| ≤ 2^0 := abs_le.mpr (Finset.mem_Icc.mp x.property)
  exact ⟨fun _ _ _ => small _,fun _ _ _ => small _,fun _ _ _ => small _,fun _ _ _ => small _⟩

theorem encode_row {t : Term n} (h : Patch.EntryBits t 0) :
    ∃ q : RowCode n, row (decode q) = row t := by
  let p : Width n := ⟨(⟨t.u,by have := t.width; omega⟩,⟨t.v,by have := t.width; omega⟩),t.width⟩
  let d (z : ℤ) (hz : |z| ≤ 2^0) : Digit 0 := ⟨z,Finset.mem_Icc.mpr (abs_le.mp hz)⟩
  exact ⟨⟨p, (fun x i a => d _ (h.1 x i a)),(fun x i a => d _ (h.2.1 x i a)),
    (fun x i a => d _ (h.2.2.1 x i a)),(fun x i a => d _ (h.2.2.2 x i a))⟩,rfl⟩

/-- Test a given family against all integer vectors in the specified box. -/
def Covers {m : ℕ} (R : ℕ) (t : Fin m → Term n) : Prop :=
  ∀ g : I n → Digit ((R+R+8)*n),
    (∀ j, (fun i => (g i).val) ⬝ᵥ row (t j) = 0) → (fun i => (g i).val) ⬝ᵥ Y = 0

instance {m : ℕ} (R : ℕ) (t : Fin m → Term n) : Decidable (Covers R t) := by
  unfold Covers
  infer_instance

def FiniteTest (D R n : ℕ) : Prop :=
  ∃ (r : Fin (2^(n/D)+1)) (q : Fin r.val → RowCode n), Covers R (fun j => decode (q j))

set_option synthInstance.maxSize 2048 in
instance (D R n : ℕ) : Decidable (FiniteTest D R n) := by
  unfold FiniteTest
  infer_instance

def passes (D R n : ℕ) : Bool := decide (FiniteTest D R n)

theorem passes_iff (D R n : ℕ) : passes D R n = true ↔ Test D R n := by
  rw [passes,decide_eq_true_eq]
  constructor
  · rintro ⟨r,q,h⟩
    refine ⟨r.val,fun i => decode (q i),Nat.le_of_lt_succ r.isLt,fun i => decode_ok _,?_⟩
    intro f hf z
    have hf' (i) : |f i| ≤ (2:ℤ)^((R+R+8)*n) := by exact_mod_cast hf i
    exact h (fun i => ⟨f i,Finset.mem_Icc.mpr (abs_le.mp (hf' i))⟩) z
  · rintro ⟨r,t,hr,bits,h⟩
    choose q hq using fun j => encode_row (bits j)
    refine ⟨⟨r,Nat.lt_succ_of_le hr⟩,q,?_⟩
    intro g z
    apply h (fun i => (g i).val)
    · intro i
      have b : |(g i).val| ≤ (2:ℤ)^((R+R+8)*n) := abs_le.mpr (Finset.mem_Icc.mp (g i).property)
      exact_mod_cast b
    · intro j
      rw [← hq j]
      exact z j

/-- Enumerate block counts. For count a the actual layer has D*step*a
wires. The second lower bound pays for the binary digits of the final coefficients. -/
def floorAt (D R step start : ℕ) :=
  max (start+1) (Patch.startExp (R+R+15) 1 D / (D*step) + 1)

def firstOn (D R step start : ℕ) (ks : List ℕ) : Option ℕ :=
  ks.find? fun a => decide (floorAt D R step start ≤ a ∧ passes D R (D*step*a) = false)

theorem failure_on {step : ℕ} (hD : 0 < D) (hp : 0 < step) (start : ℕ) (ks : List ℕ)
    (bad : (∀ a ∈ ks, floorAt D R step start ≤ a → Patch.Layer D R (D*step*a)) → False) :
    ∃ a, firstOn D R step start ks = some a ∧ a ∈ ks ∧ start < a ∧ ¬ Test D R (D*step*a) := by
  cases find : firstOn D R step start ks with
  | none =>
    exfalso
    apply bad
    intro a mem ge
    obtain ⟨pos,grow⟩ := max_le_iff.mp ge
    have pass : passes D R (D*step*a) = true := by
      cases h : passes D R (D*step*a) with
      | false => exact (List.find?_eq_none.mp find a mem (decide_eq_true ⟨ge,h⟩)).elim
      | true => rfl
    have ha := lt_of_le_of_lt (Nat.zero_le _) pos
    have enough := (Nat.lt_mul_div_succ (Patch.startExp (R+R+15) 1 D)
      (Nat.mul_pos hD hp)).le.trans (Nat.mul_le_mul_left _ grow)
    exact layer_of_test ((passes_iff ..).mp pass) (Patch.exp_bound _ _ _ hD enough)
  | some a =>
    unfold firstOn at find
    have hit := List.find?_some find
    obtain ⟨ge,miss⟩ := of_decide_eq_true hit
    exact ⟨a,rfl,List.mem_of_find?_eq_some find,(max_le_iff.mp ge).1,
      fun h => Bool.false_ne_true (miss.symm.trans ((passes_iff ..).mpr h))⟩

def paid (K : Type) [Field K] (b k : ℕ) : Set (Obj K S) :=
  stock K ^ b * {(coin K S)^k}

end Square
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
