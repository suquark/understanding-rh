import RH.Digits.Splitting.GroupPath
import RH.Digits.Splitting.BinaryInitialSplit

/-! Sequential two-summand reads with the old labels as coordinates.
All the descendants retain the sites where their sum was chosen. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.BinaryInitial

variable {Ω : Type*} {G : Filter Ω} {k I X : Type} [Field k]
  [AddCommGroup X] [Finite X] [Finite I] [Nonempty I] {m : ℕ}

private theorem tail_path (A B : ℕ → Finset Plane) (S : Finset Plane) (i : Fin (m+1)) :
    path A B S (m+1) i.succ = path (A ∘ Nat.succ) (B ∘ Nat.succ) (S ∪ B 0) m i := by
  have e : (Finset.range (i.val+1)).biUnion B =
      B 0 ∪ (Finset.range i.val).biUnion (B ∘ Nat.succ) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,Function.comp_apply]
    constructor
    · rintro ⟨j,hj,h⟩
      cases j with
      | zero => exact .inl h
      | succ j => exact .inr ⟨j, Nat.lt_of_succ_lt_succ hj, h⟩
    · rintro (h | ⟨j,hj,h⟩)
      · exact ⟨0, Nat.zero_lt_succ _,h⟩
      · exact ⟨j+1, Nat.succ_lt_succ hj,h⟩
  simp only [path, Fin.val_succ, Nat.succ_lt_succ_iff,e,Finset.union_assoc,Function.comp_apply]

/-- When a new first summand is chosen, every other index records one
term of the remaining sum. The common sites of that tail know the sum. -/
private theorem compare_child (J : Ice G k) (V : View Plane I) (x : I → X)
    (s : Fin (m+2) → Finset Plane) (t : Fin (m+1) → Finset Plane)
    (S A B : Finset Plane) (first : s 0 = S ∪ A)
    (tail : ∀ i, s i.succ = t i) (sub : ∀ i, S ∪ B ⊆ t i) :
    let Y := V.comap Prod.fst ⊔ bitDivision S A (S ∪ B) (x ∘ Prod.fst) (Prod.snd : I × X → X)
    let y (a : I × X) := x a.1 - a.2
    ∀ᶠ u in G, J.center (Y.comap Prod.fst ⊔ fanView t y) u ≤
      J.center (V.comap Prod.fst ⊔ fanView s x) u := by
  intro Y y
  let W := V.comap Prod.fst ⊔ fanView s x
  let D := (I × X) × (Fin m → X)
  let f (a : D) : Fin (m+1) → X := Fin.cons (y a.1 - ∑ j, a.2 j) a.2
  let lift (a : D) := (a.1.1, f a)
  have sum (a : D) : ∑ i, f a i = y a.1 := by
    rw [Fin.sum_univ_succ]
    simp only [f,Fin.cons_zero,Fin.cons_succ,sub_add_cancel]
  have le : Y.comap Prod.fst ⊔ fanView t y ≤ W.comap lift := by
    intro p a b h
    have part (i : Fin (m+1)) (hp : p ∈ t i) : f a i = f b i :=
      h.2 i.succ (by rw [tail]; exact hp)
    refine ⟨⟨h.1, ?_, ?_⟩, ?_⟩
    · intro hp
      have c : x a.1.1 - ∑ i, f a i = x b.1.1 - ∑ i, f b i :=
        h.2 0 (by rw [first]; exact hp)
      rw [sum,sum] at c
      simpa only [y,sub_sub_cancel] using c
    · intro hp
      change y a.1 = y b.1
      rw [←sum,←sum]
      exact Finset.sum_congr rfl (fun i _ => part i (sub i hp))
    · intro i
      refine Fin.cases (fun hp => part 0 hp) (fun j hp => part j.succ hp) i
  filter_upwards [J.center_mono le,J.center_comap_le W lift] with u h c
  exact h.trans c

private theorem path_lower (J : Ice G k) (m : ℕ) (A B : ℕ → Finset Plane)
    (S : Finset Plane) (V : View Plane I) (x : I → X) (rate : ℝ)
    (cost : ∀ j < m, ∀ T : Finset Plane, (Cell.hull (T ∪ A j)).width +
      (Cell.hull (T ∪ B j)).width - (Cell.hull ((T ∪ A j) ∪ B j)).width ≤
      (Cell.hull T).width + rate) :
    ∀ᶠ u in G, leafSum X (path A B S m) -
      ((Cell.hull S).width + m*rate) * Real.log (Nat.card X) ≤
      J.center (V.comap Prod.fst ⊔ fanView (path A B S m) x) u - J.center V u := by
  induction m generalizing I A B S with
  | zero =>
    let lift (i : I) : I × (Fin 0 → X) := (i,0)
    let W := V.comap Prod.fst ⊔ fanView (path A B S 0) x
    have le : V ≤ W.comap lift := fun _ _ _ h => h.1
    filter_upwards [J.center_mono le,J.center_comap_le W lift] with u h c
    have eq : leafSum X (path A B S 0) = (Cell.hull S).width * Real.log (Nat.card X) := by
      simp [leafSum,finsum_eq_sum_of_fintype,path]
    rw [eq,Nat.cast_zero,zero_mul,add_zero,sub_self]
    exact sub_nonneg.mpr (h.trans c)
  | succ m ih =>
    let s := path A B S (m+1)
    let t := path (A ∘ Nat.succ) (B ∘ Nat.succ) (S ∪ B 0) m
    let Y := V.comap Prod.fst ⊔ bitDivision S (A 0) (S ∪ B 0)
      (x ∘ Prod.fst) (Prod.snd : I × X → X)
    let y (a : I × X) := x a.1 - a.2
    have first : s 0 = S ∪ A 0 := by simp [s,path]
    have tail (i : Fin (m+1)) : s i.succ = t i := tail_path A B S i
    have sub (i) : S ∪ B 0 ⊆ t i := Finset.subset_union_left.trans Finset.subset_union_left
    have eq : leafSum X s =
        (Cell.hull (S ∪ A 0)).width * Real.log (Nat.card X) + leafSum X t := by
      rw [leafSum, leafSum, finsum_eq_sum_of_fintype, Fin.sum_univ_succ,
        finsum_eq_sum_of_fintype]
      simp only [first,tail]
    have go := ih (A ∘ Nat.succ) (B ∘ Nat.succ) (S ∪ B 0) Y y
      (fun j hj => cost j.succ (Nat.succ_lt_succ hj))
    have c := compare_child J V x s t S (A 0) (B 0) first tail sub
    have split := bit_lower J V S (A 0) (S ∪ B 0) x
    have union : (S ∪ A 0) ∪ (S ∪ B 0) = (S ∪ A 0) ∪ B 0 := by
      ext p
      simp only [Finset.mem_union]
      tauto
    have l := Real.log_nonneg (show (1:ℝ) ≤ Nat.card X by exact_mod_cast Nat.card_pos (α:=X))
    filter_upwards [go,c,split] with u hchild use paid
    rw [union] at paid
    change _ ≤ J.center Y u - J.center V u at paid
    change leafSum X s - _ ≤ J.center (V.comap Prod.fst ⊔ fanView s x) u - J.center V u
    rw [eq, Nat.cast_succ]
    linarith only [hchild,use,paid,mul_le_mul_of_nonneg_right (cost 0 (Nat.zero_lt_succ m) S) l]

theorem chain_lower (J : Ice G k) (V : View Plane I) (S : Finset Plane)
    (s : Fin (m+1) → Finset Plane) (x : I → X) {δ : ℝ} (h : Chain S s δ) :
    ∀ᶠ u in G, leafSum X s - ((Cell.hull S).width + δ) * Real.log (Nat.card X) ≤
      J.center (V.comap Prod.fst ⊔ fanView s x) u - J.center V u := by
  obtain ⟨A,B,rate,rfl,cost,bound⟩ := h
  have l := Real.log_nonneg (show (1:ℝ) ≤ Nat.card X by exact_mod_cast Nat.card_pos (α:=X))
  filter_upwards [path_lower J m A B S V x rate cost] with u lo
  linarith only [lo,mul_le_mul_of_nonneg_right bound l]

end UniformDigits.BinaryInitial
end
