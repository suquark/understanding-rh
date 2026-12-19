module
public import RH.Tensor.Diagonal.Map
public import Mathlib.Data.Prod.Lex

/-!
# Shortest walks to a minimum-priority site

One update chooses between the current starting point and each neighbour's
answer with the length increased by one. Compare endpoint priority first,
then length. This works for both the tree distances and the cut faces.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Walk

variable {V : Type} (rank : V → ℕ) (next : V → List V)

def score (a : V × ℕ) := toLex (rank a.1, a.2)
def step (a : V × ℕ) := (a.1, a.2 + 1)

def run : ℕ → V → V × ℕ
  | 0, v => (v,0)
  | n+1, v => List.minOn (score rank) ((v,0) :: (next v).map (fun w => step (run n w)))
      (List.cons_ne_nil _ _)

local notation "S" => score rank
local notation "R" => run rank next

theorem best (n : ℕ) (v : V) : S (R n v) ≤ S (v,0) := by
  cases n
  · exact le_rfl
  · rw [run]; exact List.apply_minOn_le_of_mem (by simp)

theorem edge (n : ℕ) {v w : V} (h : w ∈ next v) :
    S (R (n+1) v) ≤ S (step (R n w)) := by
  rw [run]
  exact List.apply_minOn_le_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem h))

theorem came (n : ℕ) (v : V) :
    R (n+1) v = (v,0) ∨ ∃ w ∈ next v, R (n+1) v = step (R n w) := by
  have h : R (n+1) v ∈ (v,0) :: (next v).map (fun w => step (R n w)) := by
    rw [run]; exact List.minOn_mem
  simpa only [List.mem_cons, List.mem_map, eq_comm (a := step _)] using h

theorem mono {a b : V × ℕ} : S (step a) ≤ S (step b) ↔ S a ≤ S b := by
  simp [score,step,Prod.Lex.toLex_le_toLex]

theorem improves (n : ℕ) (v : V) : S (R (n+1) v) ≤ S (R n v) := by
  induction n generalizing v with
  | zero => exact best _ _ _ _
  | succ n ih =>
    rcases came rank next n v with h | ⟨w,hw,h⟩
    · rw [h]; exact best ..
    · rw [h]; exact (edge rank next _ hw).trans ((mono rank).mpr (ih w))

theorem length (n : ℕ) (v : V) : (R n v).2 ≤ n := by
  induction n generalizing v with
  | zero => exact le_rfl
  | succ n ih =>
    rcases came rank next n v with h | ⟨w,hw,h⟩
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact Nat.succ_le_succ (ih w)

/-- A strict improvement in round n+1 needs n+1 sites scoring strictly
below this one. The chosen neighbour contributes the extra site. -/
theorem stable [Finite V] {n : ℕ} (hm : Nat.card V ≤ n+1) (v : V) :
    S (R (n+1) v) = S (R n v) := by
  classical
  let := Fintype.ofFinite V
  let low (k : ℕ) (x : V) := Finset.univ.filter fun y => S (R k y) < S (R k x)
  have growth (k : ℕ) (x : V) (h : S (R (k+1) x) < S (R k x)) : k+1 ≤ (low (k+1) x).card := by
    induction k using Nat.strong_induction_on generalizing x with
    | h k ih =>
      rcases came rank next k x with e | ⟨y,hy,e⟩
      · exact (h.not_ge (by rw [e]; exact best ..)).elim
      have lt : S (R k y) < S (R (k+1) x) := by
        rw [e]
        simp [score,step,Prod.Lex.toLex_lt_toLex]
      have sub : low k y ⊂ low (k+1) x := by
        refine ⟨?_, fun hsub => ?_⟩
        · exact fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (improves rank next k z).trans_lt (((Finset.mem_filter.mp hz).2).trans lt)⟩
        · have hmem := hsub (show y ∈ low (k+1) x from Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (improves rank next k y).trans_lt lt⟩)
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      apply Nat.succ_le_of_lt
      refine lt_of_le_of_lt ?_ (Finset.card_lt_card sub)
      cases k with
      | zero => exact Nat.zero_le _
      | succ l =>
        apply ih l (Nat.lt_succ_self _) y
        apply lt_of_not_ge
        intro ge
        apply h.not_ge
        rw [e]
        exact (edge rank next l hy).trans ((mono rank).mpr ge)
  apply (improves rank next n v).eq_or_lt.elim id
  intro h
  have sub : low (n+1) v ⊂ Finset.univ :=
    ⟨Finset.subset_univ _, fun e => lt_irrefl _ (Finset.mem_filter.mp (e (Finset.mem_univ v))).2⟩
  have bad := (growth n v h).trans_lt (Finset.card_lt_card sub)
  exact (bad.not_ge (by simpa [Nat.card_eq_fintype_card] using hm)).elim


/-- The endpoint cost and the distance solve the same local equations at
tree vertices and at face corners. At least one local bound must be tight. -/
structure Check (start cost dist : ℕ) (nearby : List (ℕ × ℕ)) : Prop where
  le : cost ≤ start
  zero : cost = start → dist = 0
  adj (w : ℕ × ℕ) : w ∈ nearby → cost ≤ w.1 ∧ (cost = w.1 → dist ≤ w.2 + 1)
  closer : cost ≠ start → ∃ w ∈ nearby, cost = w.1 ∧ dist = w.2 + 1

abbrev Local (cost dist : V → ℕ) (v : V) :=
  Check (rank v) (cost v) (dist v) ((next v).map fun w => (cost w,dist w))

theorem compare {rank : V → ℕ} {next : V → List V} {a f b g : V → ℕ}
    (x : ∀ v, Local rank next a f v) (y : ∀ v, Local rank next b g v) (v : V) :
    a v ≤ b v ∧ (a v = b v → f v ≤ g v) := by
  induction v using (measure g).wf.induction with
  | h v ih =>
    by_cases e : b v = rank v
    · rw [e]
      exact ⟨(x v).le, fun h => ((x v).zero h).le.trans (Nat.zero_le _)⟩
    obtain ⟨z,hz,hb,hg⟩ := (y v).closer e
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    change b v = b w at hb
    change g v = g w + 1 at hg
    obtain ⟨hp,hd⟩ := ih w (Nat.lt_of_succ_le hg.symm.le)
    obtain ⟨ha,hf⟩ := (x v).adj _ (List.mem_map_of_mem hw)
    change a v ≤ a w at ha
    change a v = a w → f v ≤ f w + 1 at hf
    omega

theorem unique {rank : V → ℕ} {next : V → List V} {a f b g : V → ℕ}
    (x : ∀ v, Local rank next a f v) (y : ∀ v, Local rank next b g v) (v : V) :
    a v = b v ∧ f v = g v := by
  have ⟨h,h'⟩ := compare x y v
  have ⟨k,k'⟩ := compare y x v
  exact ⟨h.antisymm k, (h' (h.antisymm k)).antisymm (k' (k.antisymm h))⟩

structure Correct (M : ℕ) (v : V) :
    Prop extends Local rank next (fun w => rank (R M w).1) (fun w => (R M w).2) v where
  short : (R M v).2 < M

theorem correct [Finite V] {M : ℕ} (hm : Nat.card V ≤ M) (v : V) :
    Correct rank next M v := by
  cases M with
  | zero =>
    let : Nonempty V := ⟨v⟩
    exact ((Nat.card_pos (α := V)).not_ge hm).elim
  | succ n =>
    have fixed (w : V) : rank (R (n+1) w).1 = rank (R n w).1 ∧ (R (n+1) w).2 = (R n w).2 :=
      Prod.mk.inj (toLex.injective (stable rank next hm w))
    have start := Prod.Lex.toLex_le_toLex'.mp (best rank next (n+1) v)
    refine ⟨⟨start.1,fun e => Nat.eq_zero_of_le_zero (start.2 e), ?_, ?_⟩,
      by rw [(fixed v).2]; exact Nat.lt_succ_of_le (length ..)⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      dsimp only
      rw [(fixed w).1, (fixed w).2]
      exact Prod.Lex.toLex_le_toLex'.mp (edge rank next n hw)
    · intro h
      rcases came rank next n v with e | ⟨w,hw,e⟩
      · exact (h (by simp only [e])).elim
      · refine ⟨_,List.mem_map_of_mem hw,?_,?_⟩
        · dsimp only; rw [e, (fixed w).1]; rfl
        · dsimp only; rw [e, (fixed w).2]; rfl


/-- Least port among neighbours at minimum distance. -/
def uphill (f : Port → ℕ) : Port :=
  (List.ofFn (id : Port → Port)).minOn (fun i => toLex (f i, i)) (by decide)

theorem uphill_le (f : Port → ℕ) (i : Port) :
    f (uphill f) ≤ f i ∧ (f (uphill f) = f i → uphill f ≤ i) :=
  Prod.Lex.toLex_le_toLex'.mp
    (List.apply_minOn_le_of_mem (f := fun i => toLex (f i, i))
      (show i ∈ List.ofFn (id : Port → Port) from List.mem_ofFn.mpr ⟨i,rfl⟩))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Walk
