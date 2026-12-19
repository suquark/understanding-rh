module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Powers

/-!
# Finite height expansion

Group the words in a binary power by their number of true letters.
Words in one group have the same grade. The factor lost by summing
a group is at most two to the power n. The local bounds on the two
letters reserve one bit per letter for this sum.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [Fintype X] [Fintype Y]

variable [NumberField K] [Rows K] {t : LocalIndex K}

lemma LocalBound.sum {v : Y → X → K} {a : ℝ}
    (h : ∀ y, LocalBound t (v y) a) :
    LocalBound t (∑ y, v y) (a + bits Y) := by
  cases t with
  | inl place =>
    intro x
    rw [Finset.sum_apply]
    exact (RowBound.sum _ _ (fun y _ => h y x)).mono
      (le_add_of_nonneg_right (bits_nonneg _))
  | inr =>
    let σ := Rows.arch K
    have entry (x : X) :
        ‖σ ((∑ y, v y) x)‖ ^ 2 ≤ 2 ^ bits Y * ∑ y, ‖σ (v y x)‖ ^ 2 := by
      rw [Finset.sum_apply, map_sum]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
        (fun y => ‖σ (v y x)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at cs
      exact cs.trans (mul_le_mul_of_nonneg_right (card_le_rpow_bits Y) (by positivity))
    refine (Finset.sum_le_sum (fun x _ => entry x)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun y _ => (show ∑ x, ‖σ (v y x)‖ ^ 2 ≤ _ from h y)))
      (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm, two_add,
      mul_pow, pow_two ((2:ℝ)^bits Y), mul_assoc]
    gcongr
    exact card_le_rpow_bits _

omit [Rows K] in
lemma RowBound.prod {place : Arith.FinPlace K} {I : Type*} (s : Finset I)
    (a : I → ℝ) (v : I → K) (h : ∀ i, RowBound place (a i) (v i)) :
    RowBound place (∑ i ∈ s, a i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact .of_int _ isIntegral_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

lemma LocalBound.pi [DecidableEq Y] {v : Y → X → K} {a : Y → ℝ}
    (h : ∀ y, LocalBound t (v y) (a y)) :
    LocalBound t (tpi v) (∑ y, a y) := by
  cases t with
  | inl place => exact fun x => .prod _ _ _ (fun y => h y _)
  | inr =>
    let σ := Rows.arch K
    simp only [LocalBound, tpi_apply, map_prod, norm_prod,
      Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun y x => ‖σ (v y x)‖ ^ 2)]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun y _ => h y)

variable {L : Layout S X}

private lemma fiber_count {n : ℕ} (a : Fin (n+1)) :
    bits (BinaryWords a) ≤ n := by
  have : Nonempty (BinaryWords a) := BinaryWords.inhabited a
  rw [bits_le_iff]
  have hh := Fintype.card_le_of_injective (fun f : BinaryWords a => f.val) Subtype.val_injective
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hh
  rw [Real.rpow_natCast]
  exact_mod_cast hh

/-- A word of pairs is two words. Use this identification directly so
that the row sent to the next calculation has a prescribed order. -/
def splitPair (X Y : Type) (n : ℕ) : (Fin n → X × Y) ≃ ((Fin n → X) × (Fin n → Y)) :=
  Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)

/-- Position (i,j) in the repeated power is i*n+j in the single power. -/
def flatten (X : Type) (m n : ℕ) : (Fin n → Fin m → X) ≃ (Fin (m*n) → X) where
  toFun f i := f (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1
  invFun f j i := f (finProdFinEquiv (i,j))
  left_inv f := by funext j i; simp
  right_inv f := by funext i; exact congrArg f (finProdFinEquiv.apply_symm_apply i)

def binary (w : LocalIndex K → Bool → X → K) (j : LocalIndex K → Bool → ℤ)
    (n : ℕ) : Columns K (Fin n → X) where
  I := Fin (n+1)
  row t := binaryPart (w t)
  grade t r := r.val * j t true + ((n:ℤ)-r.val) * j t false

def merge {n} (A : Columns K (Fin n → X)) (B : Columns K (Fin n → Y)) :
    Columns K (Fin n → X × Y) where
  I := A.I × B.I
  row t i := tmul (A.row t i.1) (B.row t i.2) ∘ splitPair X Y n
  grade t i := A.grade t i.1 + B.grade t i.2

def Columns.repeated (m n : ℕ) (A : Columns K (Fin (m*n) → X)) :
    Columns K (Fin n → Fin m → X) where
  I := A.I
  row t i := A.row t i ∘ flatten X m n
  grade := A.grade

omit [NumberField K] in
theorem merge_obj (L : Layout S X) (M : Layout S Y) {n}
    (A : Columns K (Fin n → X)) (B : Columns K (Fin n → Y)) (t) (i : A.I) (j : B.I) :
    (merge A B).obj ((L.prod M).pow n) t (i,j) =
      A.obj (L.pow n) t i * B.obj (M.pow n) t j :=
  Raw.obj_eq.mpr (.inl ⟨splitPair X Y n, fun _ _ _ h => ⟨fun k => (h k).1, fun k => (h k).2⟩,
    fun _ => rfl⟩)

omit [NumberField K] in
theorem repeat_obj (L : Layout S X) (m n : ℕ)
    (A : Columns K (Fin (m*n) → X)) (t) (i : A.I) :
    (Columns.repeated m n A).obj ((L.pow m).pow n) t i = A.obj (L.pow (m*n)) t i :=
  Raw.obj_eq.mpr (.inl ⟨flatten X m n, fun _ _ _ h k =>
    h (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1, fun _ => rfl⟩)

/-- The same rows are used in the height bounds, the first table and the price
comparison. A product uses pairs of row indices. Repetition preserves each index. -/
def Basis.rows {v : X → K} {d : ℕ} {a : ℝ} (r : Basis L v d a) :
    (n : ℕ) → Columns K (Fin n → X) := by
  induction r with
  | @plain X _ _ w _ _ _ _ _ => exact fun n => ⟨Unit, fun _ _ => tpow w n, fun _ _ => 0⟩
  | @two _ _ _ _ _ _ _ _ w j _ _ => exact binary w j
  | raise _ _ ih => exact ih
  | pair _ _ ih jh => exact fun n => merge (ih n) (jh n)
  | copies _ m _ ih => exact fun n => Columns.repeated m n (ih (m*n))

private lemma binary_rows {v : X → K} {u : LocalIndex K → ℝ} {a : ℝ}
    (hv : IntegralEntries v) (hu : tax u ≤ a)
    (rows : LocalIndex K → Bool → X → K) (grades : LocalIndex K → Bool → ℤ)
    (total : ∀ t, v = ∑ i, rows t i)
    (ok : ∀ t i, LocalBound t (rows t i) (u t - 1 + grades t i)) (n : ℕ) :
    (binary rows grades n).Valid (tpow v n) (n*a) (charge 1 n) := by
  have g (t : LocalIndex K) (r : Fin (n+1)) :
      let z := binaryPart (rows t) r
      let cost : ℤ := r.val * grades t true + ((n:ℤ)-r.val) * grades t false
      LocalBound t z (n * u t + cost) := by
    dsimp only
    let w := rows t
    let j := grades t
    have e := ok t
    let wt (r : Fin (n+1)) : ℤ := r.val * j true + ((n:ℤ)-r.val) * j false
    let word (f : Fin n → Bool) := tpi (fun i => w (f i))
    let F := BinaryWords r
    have wt_eq (f : F) : ∑ i, (grades t (f.val i) : ℝ) = (wt r : ℝ) := by
      rw [← Int.cast_sum, sum_bool_word, f.property,nsmul_eq_mul,nsmul_eq_mul,
        Nat.cast_sub (Nat.le_of_lt_succ r.isLt)]
    have low : bits F ≤ _ := fiber_count r
    have each (f : F) : LocalBound t (word f.val) (n * (u t - 1) + wt r) := by
      simpa only [Finset.sum_add_distrib, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using LocalBound.pi (fun i => e (f.val i))
    exact (LocalBound.sum each).mono (by linarith only [low])
  refine ⟨hv.pow n, ?_, (fun t => n*u t), by rw [tax_scale]; gcongr, ?_,g⟩
  · change (Fintype.card (Fin (n+1)) : ℝ) ≤ _
    rw [two_charge]
    simp
  · intro t
    let w := rows t
    have eq : v = ∑ i,w i := total t
    rw [eq]
    exact sum_parts w n

section Evaluation
variable {M : Layout S Y} {v : X → K} {z : Y → K} {d : ℕ} {a : ℝ}

/-- If 2^r covers m+1, then (n+1)^r covers m*n+1 for every n. -/
theorem repeat_count (m n : ℕ) :
    m*n+1 ≤ (n+1)^(Nat.clog 2 (m+1)) := by
  by_cases z : n = 0
  · simp [z]
  have lift (r : ℕ) : n*2^r + 1 ≤ (n+1)^r+n := by
    induction r with
    | zero => simp [Nat.add_comm]
    | succ r ih =>
      have a : 1 ≤ n := by omega
      have b : 1 ≤ (n+1)^r := by exact Nat.one_le_pow _ _ (by omega)
      rw [pow_succ,pow_succ]
      nlinarith [Nat.sub_add_cancel a, Nat.sub_add_cancel b,
        Nat.zero_le ((n-1)*((n+1)^r-1))]
  have h := Nat.mul_le_mul_left n (Nat.le_pow_clog (by decide : 1 < 2) (m+1))
  nlinarith only [h,lift (Nat.clog 2 (m+1))]

private theorem repeat_charge (d m n : ℕ) :
    charge d (m*n) ≤ charge (Nat.clog 2 (m+1)*d) n := by
  apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).le_iff_le.mp
  rw [two_charge,two_charge,pow_mul]
  exact_mod_cast Nat.pow_le_pow_left (repeat_count m n) d

/-- The supplied coordinates themselves give the height expansion.
The construction never chooses representatives of tensor classes. -/
theorem Basis.expand (t : Basis L v d a) :
    ∀ n : ℕ, (t.rows n).Valid (tpow v n) (n*a) (charge d n) := by
  induction t with
  | @plain X _ L v a hv u hu loc =>
    intro n
    rw [charge, Nat.cast_zero, zero_mul]
    refine ⟨hv.pow n,by change (Fintype.card Unit : ℝ) ≤ _; simp,(fun t => n*u t),by rw [tax_scale]; gcongr,
      fun t x => ?_, fun t i => ?_⟩
    · change _ = ∑ _ : Unit, tpow v n x
      simp
    · simpa only [Basis.rows,Int.cast_zero,add_zero] using (loc t).pow n
  | two hv u hu w j eq ok => exact binary_rows hv hu w j eq ok
  | raise _ ha ih =>
    intro n
    obtain ⟨hv,size,u,hu,eq,ok⟩ := ih n
    exact ⟨hv,size,u,hu.trans (by gcongr),eq,ok⟩
  | @pair X Y _ _ L M v z c d a a' r s ih jh =>
    intro n
    obtain ⟨hv,hc,u,hu,ex,fx⟩ := ih n
    obtain ⟨hz,hd,w,hw,ey,fy⟩ := jh n
    have eq : tpow (tmul v z) n = tmul (tpow v n) (tpow z n) ∘ splitPair X Y n := by
      funext p
      simp only [tpow_apply,tmul_apply,Finset.prod_mul_distrib,Function.comp_apply]
      rfl
    change (merge (r.rows n) (s.rows n)).Valid _ _ _
    rw [eq,charge_add,mul_add]
    refine ⟨fun _ => hv.prod hz _,?_,_,(tax_add u w).le.trans (add_le_add hu hw), ?_,?_⟩
    · change (Fintype.card ((r.rows n).I × (s.rows n).I) : ℝ) ≤ _
      rw [Fintype.card_prod,Nat.cast_mul,two_add]
      exact mul_le_mul hc hd (by positivity) (by positivity)
    · intro t p
      change _ = ∑ i : (r.rows n).I × (s.rows n).I,
        (r.rows n).row t i.1 ((splitPair X Y n p).1) * (s.rows n).row t i.2 ((splitPair X Y n p).2)
      rw [Fintype.sum_prod_type,Function.comp_apply,tmul_apply,ex t,ey t,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    · rintro t ⟨i,j⟩
      simp only [merge,Int.cast_add,add_add_add_comm (u t) (w t)]
      exact ((fx t i).prod (fy t j)).comap _
  | @copies X _ L v d a r m hm ih =>
    intro n
    obtain ⟨hv,size,u,hu,ex,ok⟩ := ih (m*n)
    have eq : tpow (tpow v m) n = tpow v (m*n) ∘ flatten X m n := by
      funext p
      rw [Function.comp_apply,tpow_apply,tpow_apply,← finProdFinEquiv.prod_comp,
        Fintype.prod_prod_type,Finset.prod_comm]
      simp only [flatten,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
      rfl
    change (Columns.repeated m n (r.rows (m*n))).Valid _ _ _
    rw [eq]
    refine ⟨fun _ => hv _,size.trans (two_mono (repeat_charge d m n)),
      u,hu.trans (by push_cast; exact le_of_eq (by ring)),fun t _ => ex t _,
      fun t i => (ok t i).comap _⟩

end Evaluation
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
