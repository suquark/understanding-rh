module
public import RH.Prices.Interpolate.FreeRows
public import Mathlib.Order.Filter.Finite

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter ShortFit
open scoped Classical
noncomputable section
namespace InsertRows

variable {X : Type*} {F : Filter (X → ℝ)} [F.NeBot]

/-- Select a cell in one finite grid. This does not take a nested sequence
of cells, or ask the values in the cell to be fixed. -/
theorem localize (nn : ∀ x, ∀ᶠ p in F, 0 ≤ p x)
    (cap : ∀ x, ∃ b : ℝ, ∀ᶠ p in F, p x ≤ b) (s : Finset X) {δ : ℝ} (pos : 0 < δ) :
    ∃ (H : Filter (X → ℝ)) (u : X → ℚ), H.NeBot ∧ H ≤ F ∧
      (∀ x, 0 ≤ u x) ∧ (∀ x, ∀ᶠ p in H, p x ≤ (u x:ℝ)) ∧
      ∀ᶠ p in H, ∀ x ∈ s, (u x:ℝ) ≤ p x + δ := by
  choose b top using cap
  obtain ⟨n,step⟩ := exists_nat_gt (1/δ)
  have pn : 0 < (n:ℝ) := (one_div_pos.mpr pos).trans step
  let M (x : X) := ⌈(n:ℝ)*b x⌉₊
  let Idx := ∀ i : s, Fin (M i + 1)
  let quote (j : Idx) (x : X) : ℚ :=
    if h : x ∈ s then (j ⟨x,h⟩).val / (n:ℚ) else ⌈b x⌉₊
  let inCell (j : Idx) (p : X → ℝ) := ∀ x ∈ s,
    p x ≤ (quote j x:ℝ) ∧ (quote j x:ℝ) ≤ p x + δ
  have covered : ∀ᶠ p in F, ∃ j : Idx, inCell j p := by
    filter_upwards [(eventually_all_finset s).mpr (fun x _ => (nn x).and (top x))] with p held
    have inc (i : s) : ⌈(n:ℝ) * p i⌉₊ ≤ M i :=
      Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left (held _ i.property).2 pn.le)
    refine ⟨fun i => ⟨_,Nat.lt_succ_of_le (inc i)⟩,fun x hx => ?_⟩
    simp only [quote,dite_eq_left hx,Rat.cast_div,Rat.cast_natCast]
    constructor
    · rw [le_div_iff₀ pn,mul_comm]
      exact Nat.le_ceil _
    rw [div_le_iff₀ pn]
    have m := Nat.ceil_lt_add_one (mul_nonneg pn.le (held x hx).1)
    linarith only [m,(div_lt_iff₀ pos).mp step]
  obtain ⟨j,hj⟩ := (frequently_exists (p:=inCell)).mp covered.frequently
  let H := F ⊓ Filter.principal {p | inCell j p}
  have here : ∀ᶠ p in H, inCell j p :=
    (show ∀ᶠ p in Filter.principal {p | inCell j p}, inCell j p from
      eventually_principal.mpr fun _ h => h).filter_mono inf_le_right
  refine ⟨H,quote j,frequently_iff_neBot.mp hj,inf_le_left,?_,?_,here.mono ?_⟩
  · intro x
    unfold quote
    split <;> positivity
  · intro x
    by_cases h : x ∈ s
    · exact here.mono fun _ k => (k x h).1
    filter_upwards [(top x).filter_mono (show H ≤ F from inf_le_left)] with p t
    rw [show quote j x = (⌈b x⌉₊:ℚ) from dite_eq_right h,Rat.cast_natCast]
    exact t.trans (Nat.le_ceil _)
  exact fun _ k x h => (k x h).2

end InsertRows
