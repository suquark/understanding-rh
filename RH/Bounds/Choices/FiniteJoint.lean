module
public import RH.Bounds.Choices.CounterMatch

@[expose] public section
/-! A finite page for the actual stopping test. The failed observation is
kept at equality when moving from a printed solution to a rounded one. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice ExactPrice.RationalOnly ExactPrice.Issue Algebraic
open scoped Classical
noncomputable section
namespace FiniteSheet
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) {Z : Kit K}

open ExactPrice.Temperatures ExactPrice.Temperatures.Peak ExactPrice.CommonRow

variable (t : Test Reading) (r : Batch Z)
def joint := ((pages r).both (t.rename (decode w))).protect globalKey

/-- Both the obligations and the proposed failure are imposed on one solution. -/
theorem solvable :
    (∃ u, (joint w t r).holds 0 u) ↔
      ∃ y, Algebraic.Exact r (response y) ∧ holdsAt w t (response y) := by
  constructor
  · rintro ⟨u,ok⟩
    obtain ⟨y,_,hy⟩ := Test.finds (joint w t r)
      (fun _ hd => ⟨u, Test.mono _ _ ok hd.le⟩)
    have h : ((pages r).both (t.rename (decode w))).holds 0 (columns (response y)) := by
      rw [read_clip]
      exact Test.accept globalKey hy
    obtain ⟨a,b⟩ := (pages_ok ..).mp h.1
    exact ⟨y,⟨fun _ => div_nonneg (le_max_left _ _) (Real.log_nonneg (by norm_num)),a,b⟩,h.2⟩
  · rintro ⟨y,hy,ok⟩
    refine ⟨columns (response y), Test.allow globalKey
      ⟨(pages_ok ..).mpr ⟨hy.2.1,hy.2.2⟩,ok⟩ le_rfl ?_⟩
    rintro (i|i) hi
    · rw [read_clip]
      exact le_max_left ..
    · cases hi

/-- One late test suffices, at a precision chosen for the whole failed observation. -/
theorem late (h : ¬ ∃ u, (joint w t r).holds 0 u) :
    ∀ᶠ n in atTop, exclude t (prefixAt n) = true := by
  have gap : ∃ e : ℝ, 0 < e ∧ ¬ ∃ u, (joint w t r).holds e u := by
    by_contra! many
    obtain ⟨y,_,ok⟩ := Test.finds _ many
    exact h ⟨_,ok⟩
  obtain ⟨e,he,stop⟩ := gap
  obtain ⟨m,hm,ready⟩ := ((eventually_ge_atTop (levelOf t)).and (all_at w r he)).exists
  filter_upwards [ready] with n hn
  apply (exclude_iff w t _).mpr
  intro y hy fail
  refine stop ⟨read (rounded m y),Test.allow globalKey
    ⟨(hn y hy).1,Test.mono _ _ (unchanged w m y t (hm.trans (Nat.le_succ m)) fail) he.le⟩
    he.le ?_⟩
  rintro (i|i) hi
  · change 0 ≤ (Amount.zero.larger _).val
    rw [Amount.val_larger, Amount.val_zero]
    exact le_max_left ..
  · cases hi

/-- A printed obstruction uses only one finite page of the original rules. -/
theorem finite_iff (kit : Kit K) :
    (∃ n, exclude t (prefixAt n) = true) ↔
      ∃ r : Batch kit, ¬ ∃ u, (joint w t r).holds 0 u := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨s,hs⟩ := (Certificate.on_sheet w kit (prefixAt n)).exists
    refine ⟨s,fun ok => ?_⟩
    obtain ⟨y,hy,yes⟩ := (solvable w t s).mp ok
    exact (exclude_iff w t _).mp hn y (hs y hy) yes
  · rintro ⟨s,hs⟩
    exact (late w t s hs).exists

variable (P : Plan)
def fails (k b : ℕ) := leftFail P.left (P.rows k b)

/-- Exact zero is allowed on every failed coordinate. No strict upper gap is required. -/
theorem excludes_iff (kit : Kit K) :
    Excludes P ↔ ∀ᶠ k : ℕ in atTop, ∀ b, ∀ r : Batch kit,
      ∃ u, (joint w (fails P k b) r).holds 0 u := by
  unfold Excludes
  apply eventually_congr
  refine Eventually.of_forall fun k => forall_congr' fun b => ?_
  unfold fails
  rw [← not_exists,finite_iff w (leftFail P.left (P.rows k b)) kit]
  simp

theorem shrink {s : Batch Z} (le : r ≤ s) {y} (ok : Algebraic.Exact s (response y)) :
    Algebraic.Exact r (response y) :=
  ⟨ok.1,fun i hi => ok.2.1 i (le.1 hi),fun b hb => ok.2.2 b (le.2 hb)⟩

def failedOn (k b : ℕ) := ∀ y, Algebraic.Exact r (response y) →
  holdsAt w (fails P k b) (response y)

/-- Choose the union of two finite requests. The witness may depend on the union. -/
theorem upper (live : ∀ s : Batch Z, ∃ y, Algebraic.Exact s (response y))
    (small : ∀ᶠ k : ℕ in atTop, ∀ b, ∃ s : Batch Z, failedOn w s P k b) :
    Excludes P := by
  apply (excludes_iff w P Z).mpr
  filter_upwards [small] with k hk b r'
  obtain ⟨s,hs⟩ := hk b
  obtain ⟨y,hy⟩ := live (r' ⊔ s)
  exact (solvable w _ _).mpr ⟨y,shrink _ le_sup_left hy,hs y (shrink _ le_sup_right hy)⟩

/-- The residue job tests are still required in this direction. -/
theorem lower {k : ℕ} (jobs : ℕ → Demand) (jobs_ok : Offered jobs k)
    (large : ∀ᶠ b : ℕ in atTop, P.rows k b ≠ [] ∧
      ∃ s : Batch Z, ¬ ∃ u, (joint w (fails P k b) s).holds 0 u) :
    Fixed P jobs k := by
  filter_upwards [large,Demand.sufficient jobs_ok] with b hb jobs'
  obtain ⟨s,hs⟩ := hb.2
  filter_upwards [late w _ s hs,jobs'] with n hn ok
  have occ : (P.rows k b).isEmpty = false := by
    cases e : P.rows k b with
    | nil => exact (hb.1 e).elim
    | cons => rfl
  unfold fails at hn
  simp [certify,barred,occ,hn,ok]

end FiniteSheet
end
end
