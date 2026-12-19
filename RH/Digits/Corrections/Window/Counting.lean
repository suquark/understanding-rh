module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Window.Definitions

/-!
# Counting bounds

Two key counting estimates for circuit construction. The elementary bounded-multiplicities
encoding gives a sufficient bound in both cases.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {α : Type*} [DecidableEq α] {n B : ℕ}

private def counts (s : Multiset α) (h : s.card ≤ n) : α → Fin (n + 1) :=
  fun x => ⟨s.count x, Nat.lt_succ_of_le ((s.count_le_card x).trans h)⟩

private theorem counts_inj {s t : Multiset α} {hs : s.card ≤ n} {ht : t.card ≤ n}
    (e : counts s hs = counts t ht) : s = t :=
  Multiset.ext.mpr fun x => congrArg Fin.val (congrFun e x)

/-- Bound on the number of distinct antidiagonal terms, for coefficient calculation. -/
theorem card_antidiagonal_le [Fintype α] {s : Multiset α} (h : s.card ≤ n) :
    s.antidiagonal.toFinset.card ≤ (n + 1) ^ Fintype.card α := by
  have ha (x : s.antidiagonal.toFinset) : x.val.1 + x.val.2 = s :=
    Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp x.property)
  have hc (x : s.antidiagonal.toFinset) : x.val.1.card ≤ n :=
    calc
      _ ≤ x.val.1.card + x.val.2.card := Nat.le_add_right _ _
      _ ≤ n := by rw [← Multiset.card_add, ha]; exact h
  let f := fun x => counts _ (hc x)
  have hi : Function.Injective f := by
    intro x y e
    have e₁ := counts_inj e
    have eq := (ha x).trans (ha y).symm
    rw [e₁] at eq
    exact Subtype.ext (Prod.ext e₁ (add_left_cancel eq))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ hi

/-- The number of pads is forced by the low count of the same chunk. -/
def Balanced (m : ℕ) (e : Term B) : Prop := ∀ i : Fin B,
  e.slots.count (.low i) + e.slots.count (.pad i) + (if e.pad = i then 1 else 0) = 2*m

/-- One low count per chunk, one bit count, the marked pad,
the upper degree and a flag for the trailing bit. -/
abbrev Plan (B k : ℕ) :=
  (Fin B → Fin (2*k+1)) × Fin (2*k+1) × Fin B × Fin (2*k+1) × Bool

def repetitions {k : ℕ} (m : ℕ) (v : Plan B k) : Letter B → ℕ
  | .low i => (v.1 i).val
  | .bit => v.2.1.val
  | .pad i => 2*m - (v.1 i).val - (if v.2.2.1 = i then 1 else 0)

def decode {k : ℕ} (m : ℕ) (v : Plan B k) : Term B :=
  ⟨∑ x, Multiset.replicate (repetitions m v x) x, v.2.2.1, v.2.2.2.1.val, v.2.2.2.2⟩

theorem count_decode {k : ℕ} (m : ℕ) (v : Plan B k) (x : Letter B) :
    (decode m v).slots.count x = repetitions m v x := by
  simp [decode,Multiset.count_sum',Multiset.count_replicate]

deriving instance DecidableEq for Term

def admissible (m k : ℕ) (e : Term B) : Bool :=
  decide (e.slots.card + 1 + e.high + 1 ≤ 2*k ∧
    (e.slots.map Letter.scaled).sum + 1 = 2*m*B ∧
    (e.slots.map Letter.cost).sum ≤ 2*m*B - m ∧
    ∀ i : Fin B, e.slots.count (.low i) + e.slots.count (.pad i) +
      (if e.pad = i then 1 else 0) = 2*m)

/-- Decode a finite box and reject rows violating the degree or slot bounds. -/
def balancedTable (m k B : ℕ) : Finset (Term B) :=
  ((Finset.univ : Finset (Plan B k)).image (decode m)).filter (fun e => admissible m k e = true)

theorem balancedTable_spec (m k : ℕ) (hk : 0 < k) (hB : B ≤ 2 * k) :
    (∀ e, e ∈ balancedTable m k B ↔ Term.Bounds m k e ∧ Balanced m e) ∧
      (balancedTable m k B).card ≤ (2 * k + 1) ^ (B + 4) := by
  constructor
  · intro e
    simp only [balancedTable,Finset.mem_filter,admissible,decide_eq_true_eq]
    constructor
    · rintro ⟨_,hd,hs,hc,hb⟩
      exact ⟨⟨hd,hs,hc⟩,hb⟩
    rintro ⟨⟨hd,hs,hc⟩,hb⟩
    let cnt := counts e.slots (show e.slots.card ≤ 2*k by omega)
    let v : Plan B k := ⟨fun i => cnt (.low i),cnt .bit,e.pad,⟨e.high,by omega⟩,e.extra⟩
    refine ⟨Finset.mem_image.mpr ⟨v,Finset.mem_univ _,?_⟩,hd,hs,hc,hb⟩
    refine Term.ext (Multiset.ext.mpr ?_) rfl rfl rfl
    intro x
    rw [count_decode]
    cases x with
    | bit | low => rfl
    | pad i =>
      have := hb i
      simp only [repetitions,v,cnt,counts]
      omega
  unfold balancedTable
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_univ]
  unfold Plan
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [pow_add]
  apply Nat.mul_le_mul_left
  rw [show 4 = 1 + (1+(1+1)) by decide,pow_add,pow_add,pow_add,pow_one]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
