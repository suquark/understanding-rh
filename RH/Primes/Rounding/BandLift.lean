module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Primes.Rounding.CodeCut

public import RH.Primes.Rounding.Sampling
public import RH.Primes.Bands.Scale

/-!
Construct cells by multiplying or dividing a lifted endpoint by a common factor.
Given rational endpoints and rational δ the inner endpoints are still rational.
The logarithmic trim is log (1+δ), so no score recorded at trim δ can be lost.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh

open Finset Real
noncomputable section

variable {B : ℝ} {N : ℕ} (g : Mesh B N) (a : Fin N → ℤ)

/-- Given the lifted endpoints, no new exponential evaluations are needed. -/
private def pair (r : ℝ) (i : Fin N) : ℝ × ℝ :=
  (exp (g.left i (a i)) * r, exp (g.right i (a i)) / r)

private theorem pair_logs {r : ℝ} (h : 0 < r) (i : Fin N) :
    (log (g.pair a r i).1 = g.left i (a i) + log r) ∧
    (log (g.pair a r i).2 = g.right i (a i) - log r) := by
  simp [pair, log_mul (exp_pos _).ne' h.ne', log_div (exp_pos _).ne' h.ne']

private theorem pair_lt {r : ℝ} (h : 1 ≤ r) (hs : 2 * log r < B / N / 2) (i : Fin N) :
    (g.pair a r i).1 < (g.pair a r i).2 := by
  have hr := zero_lt_one.trans_le h
  rw [← log_lt_log_iff (by unfold pair; positivity) (by unfold pair; positivity),
    (g.pair_logs a hr i).1, (g.pair_logs a hr i).2]
  linarith [(g.length i (a i)).1]

private theorem pair_sep {r : ℝ} (h : 1 ≤ r) (i j : Fin N) (hne : i ≠ j) :
    (g.pair a r i).2 ≤ (g.pair a r j).1 ∨ (g.pair a r j).2 ≤ (g.pair a r i).1 := by
  have hr := zero_lt_one.trans_le h
  have aux (u v : ℝ) (huv : u ≤ v) : exp u / r ≤ exp v * r :=
    (div_le_self (exp_pos u).le h).trans
      ((exp_le_exp.mpr huv).trans (le_mul_of_one_le_right (exp_pos _).le h))
  exact (g.separated hne (a i) (a j)).imp (aux _ _) (aux _ _)

private def indexed {r : ℝ} (h : 1 ≤ r) (hs : 2 * log r < B / N / 2) :
    Fin N ↪ ℝ × ℝ where
  toFun := g.pair a r
  inj' := by
    intro i j e
    by_contra ne
    rcases g.pair_sep a h _ _ ne with he | he <;> rw [e] at he <;>
      exact (g.pair_lt a h hs j).not_ge he

private def cells {r : ℝ} (h : 1 ≤ r) (hs : 2 * log r < B / N / 2) : Band where
  intervals := univ.map (g.indexed a h hs)
  pos := by
    intro J hJ
    obtain ⟨i,_,rfl⟩ := mem_map.mp hJ
    exact mul_pos (exp_pos _) (zero_lt_one.trans_le h)
  lt := by
    intro J hJ
    obtain ⟨i,_,rfl⟩ := mem_map.mp hJ
    exact g.pair_lt a h hs i
  separated := by
    intro J hJ K hK ne
    obtain ⟨i,_,rfl⟩ := mem_map.mp hJ
    obtain ⟨j,_,rfl⟩ := mem_map.mp hK
    exact g.pair_sep a h _ _ (fun e => ne (congrArg _ e))

private theorem cell_card {r : ℝ} (h : 1 ≤ r) (hs : 2 * log r < B / N / 2) :
    (g.cells a h hs).card = N := by simp [Band.card,cells]

private theorem cell_length {r : ℝ} (h : 1 ≤ r) (hs : 2 * log r < B / N / 2) :
    (g.cells a h hs).logLength = B - N * (2 * log r) := by
  change ∑ J ∈ univ.map (g.indexed a h hs), (log J.2 - log J.1) = _
  rw [sum_map]
  calc
    _ = ∑ i : Fin N, ((g.cut (i.val + 1) - g.cut i.val) - 2 * log r) := by
      refine sum_congr rfl fun i _ => ?_
      have hp := g.pair_logs a (zero_lt_one.trans_le h) i
      change log (g.pair a r i).2 - log (g.pair a r i).1 = _
      rw [hp.1, hp.2]
      unfold left right
      ring
    _ = _ := by
      rw [sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun n => g.cut (n+1) - g.cut n),
        sum_range_sub, g.last, g.zero]
      simp

private theorem in_cells {r : ℝ} (h : 1 ≤ r) (hs : 2 * log r < B / N / 2) (x : ℝ) :
    x ∈ (g.cells a h hs).carrier ↔
      ∃ i, exp (g.left i (a i)) * r ≤ x ∧ x ≤ exp (g.right i (a i)) / r := by
  rw [Band.mem_carrier]
  simp [cells,Set.mem_Icc]
  rfl

private theorem representative {q : ℝ} (hq : 0 < q) (g : Mesh (log q) N)
    (hz : 2 * log 1 < log q / N / 2) :
    (g.cells a (le_refl 1) hz).Covers q := by
  intro x hx
  obtain ⟨i,k,hl,hu⟩ := g.cover (log x)
  refine ⟨a i - k, (g.in_cells a _ _ _).mpr ⟨i, ?_, ?_⟩⟩
  · rw [mul_one, ← log_le_log_iff (exp_pos _) (by positivity),log_exp,
      log_mul hx.ne' (by positivity), log_zpow]
    push_cast
    unfold left at hl ⊢
    linarith
  · rw [div_one, ← log_le_log_iff (by positivity) (exp_pos _),log_exp,
      log_mul hx.ne' (by positivity), log_zpow]
    push_cast
    unfold right at hu ⊢
    linarith

private theorem closed_buffer {δ c x y : ℝ} (h : 1 ≤ 1+δ)
    (hs : 2 * log (1+δ) < B / N / 2) (hz : 2 * log 1 < B / N / 2)
    (hc : ∀ i, c ≤ exp (g.left i (a i)))
    (hx : x ∈ (g.cells a h hs).carrier) (hy : |y-x| < δ*c) :
    y ∈ interior (g.cells a (le_refl 1) hz).carrier := by
  obtain ⟨i,hl,hu⟩ := (g.in_cells a _ _ _).mp hx
  have hint : Set.Icc (exp (g.left i (a i))) (exp (g.right i (a i))) ⊆
      (g.cells a (le_refl 1) hz).carrier :=
    fun z h => (g.in_cells a _ _ _).mpr ⟨i, by simpa only [mul_one,div_one,Set.mem_Icc] using h⟩
  apply interior_mono hint
  rw [interior_Icc]
  have hδ : 0 ≤ δ := by linarith
  have hx' : c ≤ x :=
    (hc i).trans ((le_mul_of_one_le_right (exp_pos _).le h).trans hl)
  have hux := (le_div_iff₀ (zero_lt_one.trans_le h)).mp hu
  obtain ⟨hy₀,hy₁⟩ := abs_lt.mp hy
  constructor
  · linarith [mul_le_mul_of_nonneg_left (hc i) hδ]
  · linarith [mul_le_mul_of_nonneg_left hx' hδ]

/-- Exact counting at the actual trim. The sample weights here may have either sign. -/
private theorem score_exact {r : ℝ} (h : 1 < r) (hs : 2 * log r < B / N / 2)
    (P : Finset Nat.Primes) (w : Nat.Primes → ℝ) {s X : ℝ} (hs₀ : 0 < s) (hX : 0 < X) :
    (∑ i, g.score P (fun p ↦ log p.val - log X) w (log r) i (a i) (log s)) =
    ∑ p ∈ P.filter (fun p ↦ p ∈ (g.cells a h.le hs).primes (s / X)), w p := by
  unfold score
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  let y := log p.val - log X + log s
  have rep : (s / X) * p.val = exp y := by
    unfold y
    rw [exp_add, exp_sub, exp_log (by exact_mod_cast p.property.pos), exp_log hX, exp_log hs₀]
    ring
  have member : p ∈ (g.cells a h.le hs).primes (s / X) ↔
      ∃ i, g.left i (a i) + log r ≤ y ∧ y ≤ g.right i (a i) - log r := by
    rw [Band.mem_primes,rep,g.in_cells]
    conv_rhs =>
      enter [1,i]
      rw [← exp_le_exp, ← exp_le_exp (x := y), exp_add, exp_sub,
        exp_log (zero_lt_one.trans h)]
  split
  · rename_i hp
    obtain ⟨i,hil,hir⟩ := member.mp hp
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact ite_eq_left ⟨hil,hir⟩
    · intro j _ hn
      refine ite_eq_right ?_
      change ¬(g.left j (a j) + log r ≤ y ∧ y ≤ g.right j (a j) - log r)
      rintro ⟨hjl,hjr⟩
      rcases g.separated hn (a j) (a i) with hf | hf <;> linarith [log_pos h]
  · rename_i hp
    exact sum_eq_zero fun i _ ↦ ite_eq_right (fun hi => hp (member.mpr ⟨i,hi⟩))

end

section
variable {B : ℝ} {N : ℕ} (g : Mesh B N) (a : Fin N → ℤ)
/-- Both interval lists are determined solely by the same marked
cuts and the choices of integer translates. -/
@[expose] public def Lifted (r : ℝ) (G : Band) : Prop :=
  ∀ z, z ∈ G.intervals ↔ ∃ i, z =
    (exp (g.left i (a i)) * r, exp (g.right i (a i)) / r)

private lemma cells_lifted {r : ℝ} (h : 1 ≤ r) (hs : 2 * log r < B / N / 2) :
    Lifted g a r (g.cells a h hs) := by
  intro z
  simp [cells, eq_comm]
  rfl

end

/-- For the outer and inner bands the left cuts have a common integer
denominator, the final cut exponentiates to q, and all translates fit. -/
@[expose] public def Coded (b q N D : ℕ) (δ : ℝ) (L core : Band) : Prop :=
  ∃ g : Mesh (log q) N, ∃ a : Fin N → ℤ,
    g.Fixed D D ∧
    (∀ i, -log b ≤ g.left i (a i) ∧ g.right i (a i) ≤ log b) ∧
    g.Lifted a 1 L ∧ g.Lifted a (1+δ) core

/-- Produce both bands directly. Only the common factor 1+δ is used in the new endpoints. -/
public theorem rationalCells {N b m q : ℕ} (hb : 0 < (b : ℝ)) (hq : 0 < (q : ℝ))
    (g : Mesh (log q) N) {a : Fin N → ℤ}
    (ha : ∀ i, -log b ≤ g.left i (a i) ∧ g.right i (a i) ≤ log b)
    (hN : N ≤ m ^ 100) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : 2 * δ < log q / N / 2)
    (hbuffer : 1 / (m : ℝ) ^ 100 < δ * (1 / (b : ℝ)))
    (hloss : N * (2 * δ) ≤ 1 / (m : ℝ) ^ 3) :
    ∃ L core, RegularL b m q L core ∧ g.Lifted a 1 L ∧ g.Lifted a (1+δ) core ∧
      ∀ (P : Finset Nat.Primes) {w : Nat.Primes → ℝ}, (∀ p, 0 ≤ w p) →
        ∀ {s X : ℝ}, 0 < s → 0 < X →
          (∑ i, g.score P (fun p ↦ log p.val - log X) w (log (1+δ)) i (a i) (log s)) ≤
            core.weight (s / X) w := by
  have hr : 1 < 1+δ := by linarith
  have ht : log (1+δ) ≤ δ := by linarith [log_le_sub_one_of_pos (zero_lt_one.trans hr)]
  have hs : 2 * log (1+δ) < log q / N / 2 := by linarith
  have hz : 2 * log 1 < log q / N / 2 := by rw [log_one]; linarith
  have hleft (i) : 1 / (b : ℝ) ≤ exp (g.left i (a i)) := by
    simpa [exp_neg, exp_log hb] using exp_le_exp.mpr (ha i).1
  have buf := fun {x y : ℝ} hx hy =>
    g.closed_buffer a hr.le hs hz hleft (x:=x) (y:=y) hx hy
  refine ⟨g.cells a (le_refl 1) hz, g.cells a hr.le hs, ?_,
    g.cells_lifted a (le_refl 1) hz, g.cells_lifted a hr.le hs, ?_⟩
  · refine {
      subset := ?_
      card_le := (g.cell_card a _ _).le.trans hN
      fundamental := ⟨representative a hq g hz, by rw [g.cell_length,log_one];ring⟩
      core_subset := ?_
      buffer := fun _ hx _ hy ↦ buf hx (hy.trans_lt hbuffer)
      core_length := ?_
    }
    · intro x hx
      obtain ⟨i,hx₀,hx₁⟩ := (g.in_cells a _ _ _).mp hx
      rw [mul_one] at hx₀
      rw [div_one] at hx₁
      exact ⟨(hleft i).trans hx₀,
        hx₁.trans ((exp_le_exp.mpr (ha i).2).trans_eq (exp_log hb))⟩
    · intro x hx
      apply interior_subset
      refine buf hx ?_
      rw [sub_self,abs_zero]
      positivity
    · rw [g.cell_length]
      exact sub_le_sub_left ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2))
          (Nat.cast_nonneg N)).trans hloss) _
  · intro P w hw s X hs₀ hX
    apply (g.score_exact a hr hs P w hs₀ hX).le.trans
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
      (fun p _ _ ↦ hw p)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
