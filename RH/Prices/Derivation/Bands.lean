module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.Trial
public import RH.Prices.Derivation.IntPanel

/-! Edge intervals use rational endpoints. Testing a proposed price only
requires finite feasibility, on the same inequalities as the printed table. -/
@[expose] public section
open GridApprox
namespace Certified.Numeric.Trial
variable {I : Type} {n : ℕ}
variable (t : Trial I n) (u : I → Site) (δ : ℚ)

def close (x : Fin n → ℝ) :=
  (∀ i, 0 ≤ x i) ∧
  (∀ p ∈ t.products, x p.2.2 = x p.1 + x p.2.1) ∧
  (∀ p ∈ t.tests, ∃ j ∈ p.2, x p.1 ≤ x j) ∧
  ∀ i j, |x (t.edge i j) - dist (position (u i)) (position (u j))| ≤ (δ:ℝ)

/-- Round a distance upwards to the next multiple of 1/m, then move
back by 2δ. Only the squared distance is needed. -/
def start (i j : I) : ℚ :=
  let m := ⌊1/δ⌋₊ + 1
  (IntPanel.charge m false (gram u i j) : ℚ) / m - 2*δ

lemma start_bounds (hd : 0 < δ) (i j : I) :
    let d := dist (position (u i)) (position (u j))
    d - 2*δ ≤ (start u δ i j:ℝ) ∧ (start u δ i j:ℝ) ≤ d - δ := by
  let d := dist (position (u i)) (position (u j))
  let m := ⌊1/δ⌋₊ + 1
  have hm : 0 < (m:ℝ) := by positivity
  have hi : (1:ℝ)/(δ:ℝ) < (m:ℝ) := by
    unfold m
    push_cast
    exact_mod_cast Nat.lt_floor_add_one (1/δ)
  have step := (div_lt_iff₀ (by exact_mod_cast hd : 0 < (δ:ℝ))).mp hi
  have lower := Int.le_ceil ((m:ℝ)*d)
  have upper := Int.ceil_lt_add_one ((m:ℝ)*d)
  have rule : (start u δ i j:ℝ) = (⌈(m:ℝ)*d⌉:ℝ)/m - 2*δ := by
    unfold start
    dsimp only
    rw [IntPanel.charge_eq _ _ _ (gram_eq u i j) (by simp [dist_nonneg])]
    unfold m d
    push_cast
    rfl
  rw [rule]
  have lo : d ≤ (⌈(m:ℝ)*d⌉:ℝ) / m := (le_div_iff₀ hm).mpr (by rw [mul_comm];exact lower)
  have up : (⌈(m:ℝ)*d⌉:ℝ) / m < d + δ :=
    (div_lt_iff₀ hm).mpr (by linarith only [upper,step])
  change d - _ ≤ _ ∧ _ ≤ d - _
  constructor <;> linarith only [lo,up]

open ExactPrice

/-- All constants in these tests are rational numbers of bits. One bit
has value log 2 in the finite elimination routine. -/
def bitCost (q : ℚ) : Lin (Fin n) := (Lin.log 2).mul q

def page (k : Fin n) (q : ℚ) : Test (Fin n) :=
  .both (.le (.var k) (bitCost q)) <|
  .both (.all (fun i => .le .zero (.var i)) (List.finRange n)) <|
  .both (.all (fun p => .eq (.var p.2.2) (.plus (.var p.1) (.var p.2.1))) t.sums) <|
  .both (.all (fun p => .any (fun j => .le (.var p.1) (.var j)) p.2) t.clauses) <|
  .all (fun p : I × I =>
    let i := t.edge p.1 p.2
    let l := start u δ p.1 p.2
    .both (.le (bitCost l) (.var i)) (.le (.var i) (bitCost (l+3*δ)))) t.pairs

def fits (v : Fin n → ℝ) :=
  (∀ i, 0 ≤ v i) ∧
  (∀ p ∈ t.products, v p.2.2 = v p.1 + v p.2.1) ∧
  (∀ p ∈ t.tests, ∃ j ∈ p.2, v p.1 ≤ v j) ∧
  ∀ i j, (start u δ i j:ℝ) ≤ v (t.edge i j) ∧
    v (t.edge i j) ≤ (start u δ i j:ℝ) + 3 * δ

lemma page_ok (k : Fin n) (q : ℚ) (v : Fin n → ℝ) :
    (t.page u δ k q).holds 0 (fun i => v i * Real.log 2) ↔
      v k ≤ (q:ℝ) ∧ t.fits u δ v := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have nul (x : ℝ) : |x| ≤ 0 ↔ x = 0 := abs_nonpos_iff
  simp only [page,Test.holds,Test.le_ok,Test.eq_ok,Test.all_ok,Test.any_ok,
    List.mem_finRange,products,tests,Finset.forall_mem_image, List.mem_toFinset,t.covers,true_implies, sub_nonpos,
    nul,sub_eq_zero,bitCost,Lin.eval,Lin.eval_log,Lin.eval_zero,
    Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat, Nat.cast_ofNat,
    ← add_mul,mul_le_mul_iff_left₀ pos, mul_left_inj' pos.ne',
    mul_nonneg_iff_of_pos_right pos,Prod.forall,fits]

theorem refused (k : Fin n) (q : ℚ) :
    (t.page u δ k q).reject = true ↔ ∀ v, t.fits u δ v → (q:ℝ) < v k := by
  rw [Test.reject_iff]
  constructor
  · intro h v ok
    exact lt_of_not_ge fun low => h _ ((t.page_ok u δ k q v).mpr ⟨low,ok⟩)
  intro h x yes
  have l : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have a := (t.page_ok u δ k q (fun i => x i / Real.log 2)).mp
  simp only [div_mul_cancel₀ _ l] at a
  obtain ⟨b,d⟩ := a yes
  exact (h _ d).not_ge b

lemma lower (hd : 0 < δ) {k : Fin n} {q : ℚ} (pass : (t.page u δ k q).reject = true)
    {v : Fin n → ℝ} (a : t.close u δ v) : (q:ℝ) ≤ v k := by
  refine ((t.refused u δ k q).mp pass v ⟨a.1,a.2.1,a.2.2.1,fun i j => ?_⟩).le
  have h := start_bounds u δ hd i j
  dsimp only at h
  have e := abs_le.mp (a.2.2.2 i j)
  constructor <;> linarith only [h.1,h.2,e.1,e.2]

lemma near (hd : 0 < δ) {v} (f : t.fits u δ v) : t.close u (2*δ) v := by
  refine ⟨f.1,f.2.1,f.2.2.1,fun i j => ?_⟩
  have h := start_bounds u δ hd i j
  dsimp only at h
  have e := f.2.2.2 i j
  push_cast
  exact abs_le.mpr (by constructor <;> linarith only [h.1,h.2,e.1,e.2])

end Certified.Numeric.Trial
