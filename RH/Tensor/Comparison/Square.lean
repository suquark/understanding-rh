module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Edges.Crossing
public import Mathlib.Data.Int.Interval
public import RH.Tensor.Comparison.Codes
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import RH.Tensor.Comparison.DirectRow
public import RH.Tensor.Cost.Labels
public import RH.Tensor.Duality.Separation
public import RH.Geometry.Grid.Plane
import Mathlib.Data.Int.NatAbs

/-!
# A four-point price directly from the diagonal obstruction

Zero-one contractions count assignments. The finite mesh supplies
coefficients of bounded height. The integer search tests complete blocks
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

/-- Each row gets one coefficient modulo 2^(p+q). The cost and row count
bounds leave enough room for amplification within the given dual test. -/
lemma realize {m : ℕ} (hn : 0 < n) (t : Fin m → Term n)
    (bits : ∀ j, Patch.EntryBits (t j) 0)
    (size : ((R+R+15)*n)*m ≤ 2^(8*n))
    (test : ∀ f : I n → ℤ, (∀ i, |(f i : ℝ)| ≤ 2^((R+R+8)*n)) →
      (∀ j, f ⬝ᵥ row (t j) = 0) → f ⬝ᵥ Y = 0) :
    ∃ c : Fin m → ℤ, (∀ j, |c j| ≤ 2^((R+R+15)*n)) ∧
      ∀ x : I n, Patch.Almost (R*n) (Y x)
        (((∑ j, c j * row (t j) x : ℤ):ℝ) / (2:ℝ)^((R+15)*n)) := by
  let p := (R+15)*n
  let q := R*n
  have budget : ((2^(q+q):ℕ):ℝ) * ((2^(8*n):ℕ):ℝ) = 2^((R+R+8)*n) := by
    push_cast
    rw [← pow_add, show q+q+8*n=(R+R+8)*n by unfold q; ring]
  obtain ⟨c,d,b,close⟩ := Dual.finite_mesh (fun j => row (t j)) Y (2^p) (2^q)
    (by positivity) (by positivity) (2^(q+q)) (2^(8*n)) (by positivity) (by positivity)
    (by rw [← pow_add, Fintype.card_fin, show p+q=(R+R+15)*n by unfold p q; ring]
        rw [show (2:ℤ)^((R+R+15)*n) = ↑((2:ℕ)^((R+R+15)*n)) by push_cast; rfl,
          Int.toNat_natCast,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) size)
    (2^(2*n)) (by
      rw [budget,cardI,← pow_add, ← pow_add]
      push_cast
      rw [← pow_add]
      apply pow_lt_pow_right₀ (by norm_num)
      unfold p q
      simp only [add_mul]
      omega)
    (fun j i => by exact_mod_cast row_bound (bits j) i) (by rw [budget]; exact test)
  refine ⟨c,fun j => ?_,fun i => ?_⟩
  · rw [abs_of_nonneg (b j).1]
    have z := (b j).2.le
    rw [← pow_add,show p+q=(R+R+15)*n by unfold p q; ring] at z
    exact z
  · refine ⟨(2:ℝ)^q*d i, ⟨d i,by rw [zpow_natCast]⟩, ?_⟩
    have z := close i
    simp only [Int.cast_pow, Nat.cast_pow, Int.cast_ofNat, Nat.cast_ofNat] at z
    rw [pow_add, ← div_div,div_self (by positivity)] at z
    rw [Patch.Below,zpow_neg,zpow_natCast,← one_div]
    exact z

/-- Keep the four unit tables. Only the scalar coefficient needs digits. -/
lemma layer_of_test (hn : 0 < n) (ok : Test D R n)
    (cost : (R+R+15)*n + 1 ≤ 2^(n/D)) : Patch.Layer D R n := by
  obtain ⟨m,t,card,bits,test⟩ := ok
  have size : ((R+R+15)*n)*m ≤ 2^(8*n) := by
    refine (Nat.mul_le_mul ((Nat.le_succ _).trans cost) card).trans ?_
    rw [← pow_add]
    have := Nat.div_le_self n D
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨c,small,close⟩ := realize (R := R) hn t bits size test
  let b := (R+R+15)*n
  let p := (R+15)*n
  choose g hg eg using fun j => Patch.exists_digits b (c j) (small j)
  let S := Fin m × Fin (b+1)
  let u (i : S) := scale (t i.1) (g i.1 i.2) p
  let z (i : S) : Term n := {u i with e := i.2.val + (u i).e}
  let e := (Fintype.equivFin S).symm
  have lim : b+1 ≤ 2^(n/D) := cost
  refine ⟨_,fun j => z (e j),?_,?_,?_⟩
  · rw [two_mul,pow_add,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul card lim
  · intro j
    have h1 : |g (e j).1 (e j).2| ≤ (2:ℤ)^0 := by simpa using hg (e j).1 (e j).2
    exact scale_bits (p := p) (bits _) h1
  · intro a b' y d
    let x : I n := ((a,y),(b',d))
    have target : (Y x : ℝ) = if a=y ∧ b'=d then 1 else 0 := by simp [Y,x]
    have digit (i : S) : Patch.value (z i) a b' y d =
        (2:ℝ)^i.2.val * (((g i.1 i.2 * row (t i.1) x : ℤ) : ℝ) / (2:ℝ)^p) := by
      rw [← scale_value (t i.1) (g i.1 i.2) p x]
      change (2:ℝ)^(↑i.2.val + (u i).e) * ((u i).contract a b' y d : ℝ) = _
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,mul_assoc]
    rw [← target, e.sum_comp (fun i => Patch.value (z i) a b' y d),Fintype.sum_prod_type]
    have sum : ∑ i : Fin m, ∑ j : Fin (b+1), Patch.value (z (i,j)) a b' y d =
        (((∑ i, c i * row (t i) x : ℤ) : ℝ) / (2:ℝ)^p) := by
      rw [Int.cast_sum,Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eg i, Finset.sum_mul,Int.cast_sum,Finset.sum_div]
      simp only [digit, Int.cast_mul,Int.cast_pow, Int.cast_ofNat, mul_assoc, mul_div_assoc]
    rw [sum]
    exact close x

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

/-- Only the contraction is used. The exponent can be set to zero. -/
def decode (q : RowCode n) : Term n :=
  ⟨q.1.val.1.val,q.1.val.2.val,q.1.property,
   fun x i j => (q.2.1 x i j).val,fun x i j => (q.2.2.1 x i j).val,
   fun x i j => (q.2.2.2.1 x i j).val,fun x i j => (q.2.2.2.2 x i j).val,0⟩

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
wires. The second lower bound pays for the rounding in layer_of_test. -/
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
    exact layer_of_test (by positivity) ((passes_iff ..).mp pass) (Patch.exp_bound _ _ _ hD enough)
  | some a =>
    unfold firstOn at find
    have hit := List.find?_some find
    obtain ⟨ge,miss⟩ := of_decide_eq_true hit
    exact ⟨a,rfl,List.mem_of_find?_eq_some find,(max_le_iff.mp ge).1,
      fun h => Bool.false_ne_true (miss.symm.trans ((passes_iff ..).mpr h))⟩

end Square

section
variable {K S : Type} [Field K] [Finite S] [Nonempty S] {b k m : ℕ}
  {V : Set (Obj K S)} {y : Obj K S} {c : ℝ}

/-- A row is indexed by one mask and one assignment of the shared bits.
Use the same source and output coordinates throughout the linear expansion. -/
lemma fix_bits {N : ℕ} (cap : (N : ℝ) ≤ 2^((1/2:ℝ)*m))
    (hy : MaskSum (V^b * {(coin K S)^k}) m y N) :
    DualBound (images V (b*m)) c (1/2*(m:ℝ) + ↑(k*m:ℕ)) y := by
  obtain ⟨v,hv,s,I,_,w,d,rfl,hi,e,h⟩ := hy
  rw [mul_pow,← pow_mul,Set.singleton_pow,← pow_mul,coin,Raw.label_pow] at hv
  obtain ⟨z,hz,_,rfl,eq⟩ := hv
  obtain ⟨r,rfl⟩ := z.exists_rep
  let X := Fin (k*m) → Fin 2
  let u := Raw.label K (id : S → S) X
  have same : (r.prod u).obj = v.obj := by rw [Raw.prod_obj]; exact eq
  choose f loc bd val using fun i => (h i).reindex same (u:=Raw.of s.lay (w i)) rfl
  let column (p : I × X) (j : s.X) : K :=
    ∑ᶠ t, r.val t * (f p.1 ((t,fun _ => p.2),j) : K)
  have split (i) := shared_slices (J:=X) r (Raw.of s.lay (w i))
    (Int.castRingHom K) (f i) (loc i) (val i)
  let _ := Fintype.ofFinite s.X
  refine Tests.ticket (Tests.of_sum s.lay s.val Finset.univ column (fun p => d p.1) ?_ ?_ ?_)
  · rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,
        Finset.card_univ,Fintype.card_prod,Nat.cast_mul]
    apply mul_le_mul (hi.trans cap) _ (Nat.cast_nonneg _) (by positivity)
    simp [X]
  · intro j
    rw [e,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change d i * w i j = ∑ x : X, d i * column (i,x) j
    rw [← Finset.mul_sum]
    exact congrArg (d i * ·) (((split i).1 j).trans (Finset.sum_congr rfl fun x _ => one_mul (column (i,x) j)))
  · rintro ⟨i,x⟩ _
    exact ⟨r,_,hz,rfl,_,(split i).2 x,fun _ => bd i _,fun _ => rfl⟩

end

namespace Square

variable {K : Type} [Field K] {D R b k m : ℕ}

def paid (K : Type) [Field K] (b k : ℕ) : Set (Obj K S) :=
  stock K ^ b * {(coin K S)^k}

/-- At the actual test length, exposing k bits per block costs k*m.
The remaining bit per block suffices for the masks and the word bound. -/
lemma test_blocks [CharZero K] (hD : 0 < D) (e : b = D*(k+1))
    {A : Alpha K S} {N : ℕ} (cap : (N : ℝ) ≤ 2^((1/2:ℝ)*m))
    (expand : ∀ y ∈ Words A m, MaskSum (paid K b k) m y N)
    (h : DualBound (Words A m) (↑((R+R+8)*b:ℕ)*m) (1/2*(m:ℝ))
      (((cross K 1).obj^b)^m)) : Test D R (b*m) := by
  have pay := h.trans fun y hw => fix_bits cap (expand y hw)
  rw [← pow_mul,Nat.cast_mul,mul_assoc,← Nat.cast_mul] at pay
  refine test_of_words (K:=K) R hD (by rw [e,mul_assoc]; exact dvd_mul_right ..)
    (pay.mono Set.Subset.rfl le_rfl (le_of_eq ?_))
  rw [e]
  push_cast
  field_simp
  ring

end Square
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
