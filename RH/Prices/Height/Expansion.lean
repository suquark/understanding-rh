module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Powers

/-!
# Finite height expansion

Use all the coefficients of the finite sum at each place. If its
exponents lie in [-D,D], the nth power has at most 2nD+1 terms,
including zero coefficients. The same indices serve all places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [Fintype X] [Fintype Y]

variable [NumberField K] [Rows K] {t : LocalIndex K}

variable {L : Layout S X}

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

def graded (w : LocalIndex K → GradedSum K X) (n : ℕ) : Columns K (Fin n → X) :=
  let D := (Finset.univ.sup fun t => (w t).limit)
  { I := ↥(Finset.Icc (-(↑(n*D:ℕ):ℤ)) (↑(n*D:ℕ):ℤ))
    row := fun t i => (w t).term n i.val
    grade := fun _ i => i.val }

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
  | graded _ _ _ w _ _ => exact TensorHeight.graded w
  | raise _ _ ih => exact ih
  | pair _ _ ih jh => exact fun n => merge (ih n) (jh n)
  | copies _ m _ ih => exact fun n => Columns.repeated m n (ih (m*n))

lemma term_count (n D : ℕ) : 2*(n*D)+1 ≤ (n+1)^(2*D) := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ n by linarith) (2*D)
  rw [add_comm 1 (n:ℝ)] at h
  have e : (↑(2*(n*D)+1:ℕ):ℝ) ≤ (↑(n+1:ℕ):ℝ)^(2*D) := by
    push_cast at h ⊢
    linarith
  exact_mod_cast e

private lemma graded_rows {v : X → K} {u : LocalIndex K → ℝ} {a : ℝ}
    (hv : IntegralEntries v) (hu : tax u ≤ a)
    (w : LocalIndex K → GradedSum K X) (total : ∀ t, (w t).value = v)
    (ok : ∀ t, (w t).Fits t (u t)) (n : ℕ) :
    (graded w n).Valid (tpow v n) (n*a)
      (charge (2 * Finset.univ.sup fun t => (w t).limit) n) := by
  let D := Finset.univ.sup fun t => (w t).limit
  let s := Finset.Icc (-(↑(n*D:ℕ):ℤ)) (↑(n*D:ℕ):ℤ)
  refine ⟨hv.pow _,?_,fun t => n*u t,by rw [tax_scale]; gcongr,fun t x => ?_,fun t i => ?_⟩
  · change (Fintype.card ↥s:ℝ) ≤ (2:ℝ)^charge (2*D) n
    rw [Fintype.card_coe,two_charge]
    have e : s.card = 2*(n*D)+1 := by unfold s;rw [Int.card_Icc];omega
    rw [e]
    exact_mod_cast term_count n D
  · have lt : (w t).limit ≤ D := Finset.le_sup (f:=fun t => (w t).limit) (Finset.mem_univ t)
    have good : ∀ i : ℤ, i.natAbs ≤ n*(w t).limit → i ∈ s := by
      intro i hi
      have := hi.trans (Nat.mul_le_mul_left n lt)
      exact Finset.mem_Icc.mpr (by omega)
    change tpow v n x = ∑ i : ↥s, (w t).term n i.val x
    simpa only [Finset.sum_subtype (p:=fun j => j ∈ s) s (fun _ => Iff.rfl) (fun j => (w t).term n j x),total] using
      ((w t).collect n s good x).symm
  · exact (w t).norm (ok t) n i.val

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
  | graded hv u hu w eq ok => exact graded_rows hv hu w eq ok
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
