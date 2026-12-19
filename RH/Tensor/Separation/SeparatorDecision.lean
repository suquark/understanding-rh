module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Separation.SeparatorTree
public import RH.Tensor.Separation.SeparatorProgress

/-!
# A bounded-arity decision rule

Retain the first 32 distinct earlier surviving neighbors in name order,
padding with the part's own name. Check their multiplicities. If the
list omits any neighbor, the full degree bound already pays for the
average multiplicity over the earlier surviving neighbors.

The round's decisions are unique by priority-order triangularity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Finset

abbrev Trial := Fin 32

variable {M : ℕ}

def Fresh (q : Trial → Fin M) (k : Trial) (j : Fin M) : Prop :=
  ¬ ∃ l, l < k ∧ q l = j

def Covers (i : Fin M) (q : Trial → Fin M) (j : Fin M) : Prop :=
  ∀ k, (∃ l, l < k ∧ q l = j) ∨ (q k ≠ i ∧ q k ≤ j)

/-- At slot k take the least name not already used. -/
def next (w : Fin M → ℕ) (i : Fin M) (q : Trial → Fin M) (k : Trial) : Fin M :=
  let s := univ.filter fun j => 0 < w j ∧ ¬ (∃ l, l < k ∧ q l = j)
  if h : s.Nonempty then s.min' h else i

theorem next_dep (w : Fin M → ℕ) (i : Fin M) (k : Trial) (q r : Trial → Fin M)
    (h : ∀ l, l < k → q l = r l) : next w i q k = next w i r k := by
  have eq : ∀ j, (∃ l, l < k ∧ q l = j) ↔ ∃ l, l < k ∧ r l = j := by
    intro j
    exact exists_congr fun l => and_congr_right fun lt => by rw [h l lt]
  simp only [next, eq]

/-- One new entry at each pass. The first k entries are final after k passes. -/
def scan (w : Fin M → ℕ) (i : Fin M) : ℕ → Vector (Fin M) 32
  | 0 => Vector.replicate 32 i
  | n+1 => let q := scan w i n
           if h : n < 32 then q.set n (next w i q.get ⟨n,h⟩) h else q

def names (w : Fin M → ℕ) (i : Fin M) := (scan w i 32).get

theorem names_iff (w : Fin M → ℕ) (i : Fin M) (q : Trial → Fin M) :
    (∀ k, q k = next w i q k) ↔ q = names w i := by
  have : Nonempty (Fin M) := ⟨i⟩
  obtain ⟨r, hr, uniq⟩ := triangular wellFounded_lt (next w i) (next_dep w i)
  have eq (n : ℕ) (k : Trial) (h : k.val < n) : (scan w i n).get k = r k := by
    induction n generalizing k with
    | zero => omega
    | succ n ih =>
      rw [scan]
      split
      · next hn =>
          rw [show ∀ v : Vector (Fin M) 32, v.get k = v[k.val] from fun _ => rfl]
          by_cases e : k.val = n
          · subst n
            rw [Vector.getElem_set_self, hr]
            exact next_dep w i _ _ _ (fun l hl => ih l hl)
          · rw [Vector.getElem_set_ne _ _ (Ne.symm e)]
            exact ih k (by omega)
      · exact ih k (by omega)
  rw [show names w i = r from funext fun k => eq 32 k k.isLt]
  exact ⟨uniq q, fun e => e.symm ▸ hr⟩

theorem names_check {w : Fin M → ℕ} {i : Fin M} (zero : w i = 0)
    (q : Trial → Fin M) :
    ((∀ k, q k = i ∨ 0 < w (q k) ∧ Fresh q k (q k)) ∧
      (∀ j, 0 < w j → Covers i q j)) ↔ q = names w i := by
  rw [← names_iff]
  constructor
  · rintro ⟨pos, ok⟩ k
    unfold next
    dsimp only
    split
    · next hs =>
        let s := univ.filter fun j => 0 < w j ∧ ¬ (∃ l, l < k ∧ q l = j)
        have h := (mem_filter.mp (min'_mem s hs)).2
        have e := (ok _ h.1 k).resolve_left h.2
        exact le_antisymm e.2 (min'_le s _ (mem_filter.mpr
          ⟨mem_univ _, (pos k).resolve_left e.1⟩))
    · next hs =>
        exact (pos k).resolve_right fun h => hs ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  · intro h
    constructor
    · intro k
      rw [h k, next]
      split
      · next hs => exact .inr (mem_filter.mp (min'_mem _ hs)).2
      · exact .inl rfl
    · intro j hj k
      apply or_iff_not_imp_left.mpr
      intro fresh
      let s := univ.filter fun j => 0 < w j ∧ ¬ (∃ l, l < k ∧ q l = j)
      have mem : j ∈ s := mem_filter.mpr ⟨mem_univ _, hj, fresh⟩
      have hs : s.Nonempty := ⟨j,mem⟩
      have pos := (mem_filter.mp (min'_mem s hs)).2.1
      rw [h k, next, dite_eq_left hs]
      exact ⟨fun e => by rw [e, zero] at pos; omega, min'_le s _ mem⟩

def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M) : Prop :=
  ((∀ k, ¬P k) ∧ x = i) ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l

theorem pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) :
    ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min {k | P k} h
    refine ⟨q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp (min l hl)⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
    · exact (no k hk).elim
    · rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  · have := not_exists.mp h
    simp [Pick, this]

/-- Greater load, then lower name first. -/
abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ (h = h' ∧ i < j)

theorem before_wf (h : Fin M → ℕ) :
    WellFounded (fun i j => Before i j (h i) (h j)) := by
  let r i j := Before i j (h i) (h j)
  have : IsTrans _ r := ⟨by intros; unfold r Before at *; omega⟩
  have : Std.Irrefl r := ⟨by intros; unfold r Before at *; omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

open Classical in
def tally (f : Fin M → Fin M) (i j : Fin M) : ℕ :=
  if Before j i (load G p Q j) (load G p Q i) ∧ f j = j then wt G p i j else 0

def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, let w := tally G p Q f i
       let q := names w i
       Pick i q (fun k => load G p Q i < 32 * Q * w (q k)) (f i)

theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let choose (i : Fin M) (w : Fin M → ℕ) := pick i (names w i)
    (fun k => load G p Q i < 32 * Q * w (names w i k))
  let F f i := (choose i (tally G p Q f i)).exists.choose
  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    have eq : tally G p Q f i = tally G p Q g i := by
      funext j
      unfold tally
      exact if_congr (and_congr_right fun e => by rw [h j e]) rfl rfl
    simp only [F, eq]
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · exact (hf i).symm ▸ (choose ..).exists.choose_spec
  · exact (choose ..).unique (hg i) (choose ..).exists.choose_spec

variable {G p Q} {f : Fin M → Fin M}

theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    f (f i) = f i ∧ load G p Q i < 32 * Q * wt G p i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨k, ok, e, _⟩
  · exact (hi e).elim
  rw [← e, tally] at ok
  split at ok
  · next x => exact ⟨x.2, ok⟩
  · simp at ok

/-- A center may miss a heavy neighbor, but then it has at least 32
earlier neighbors to share the charge. -/
theorem Rule.light (h : Rule G p Q f) (i) (hi : f i = i) :
    (∑ j, 32 * Q * tally G p Q f i j) ≤
      ∑ j, if 0 < tally G p Q f i j then load G p Q i else 0 := by
  let w := tally G p Q f i
  let q := names w i
  have zero : w i = 0 := ite_eq_right (by simp [Before])
  obtain ⟨hit, cover⟩ := (names_check zero q).mpr rfl
  by_cases full : ∀ j, 0 < w j → ∃ k, q k = j
  · refine sum_le_sum fun j _ => ?_
    change 32 * Q * w j ≤ if 0 < w j then _ else 0
    split
    · next pos =>
        obtain ⟨k, rfl⟩ := full j pos
        rcases h i with ⟨no, _⟩ | ⟨l, ok, e, _⟩
        · exact not_lt.mp (no k)
        · change load G p Q i < 32 * Q * w _ at ok
          rw [←e, hi, zero, mul_zero] at ok
          omega
    · next neg => simp [Nat.eq_zero_of_not_pos neg]
  push Not at full
  obtain ⟨j,pos,miss⟩ := full
  have active (k) : 0 < w (q k) ∧ Fresh q k (q k) :=
    (hit k).resolve_left ((cover j pos k).resolve_left
      (fun ⟨l,_,e⟩ => miss l e)).1
  have inj : Function.Injective q := by
    intro k l e
    rcases lt_trichotomy k l with lt|eq|gt
    · exact ((active l).2 ⟨k,lt,e⟩).elim
    · exact eq
    · exact ((active k).2 ⟨l,gt,e.symm⟩).elim
  have many : 32 ≤ (univ.filter fun j => 0 < w j).card := by
    have sub : univ.image q ⊆ univ.filter fun j => 0 < w j :=
      image_subset_iff.mpr fun k _ => mem_filter.mpr ⟨mem_univ _,(active k).1⟩
    simpa [card_image_of_injective _ inj, Trial] using card_le_card sub
  have sub : ∑ j, w j ≤ degree G p i := sum_le_sum fun j _ => by
    unfold w tally; split <;> omega
  rw [←mul_sum, mul_assoc, ←sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
  exact Nat.mul_le_mul many ((Nat.mul_le_mul_left Q sub).trans (Nat.le_add_right ..))

theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).1
  heavy i e := (h.ok i e).2
  light := by
    let L := load G p Q
    let w := tally G p Q f
    let a i j := if f i = i then 32 * Q * w i j else 0
    let b i j := if f i = i ∧ 0 < w i j then L i else 0
    have rows : ∑ i, ∑ j, a i j ≤ ∑ i, ∑ j, b i j := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : f i = i
      · simpa only [a,b,hi,ite_true,true_and] using h.light i hi
      · simp [a,b,hi]
    have both (i j) : (if f i = i ∧ f j = j then 32 * Q * wt G p i j else 0) =
          a i j + a j i ∧
        b i j + b j i ≤ if 0 < wt G p i j then min (L i) (L j) else 0 := by
      by_cases e : i = j
      · simp [a,b,w,tally,e,wt]
      dsimp only [a,b,w,tally,L]
      simp only [wt_symm G p j i]
      by_cases first : Before j i (load G p Q j) (load G p Q i)
      · have last : ¬Before i j (load G p Q i) (load G p Q j) := by
          unfold Before at *; omega
        have le : load G p Q i ≤ load G p Q j := by unfold Before at first;omega
        simp [first,last,min_eq_left le,ite_and];split_ifs <;> omega
      · have last : Before i j (load G p Q i) (load G p Q j) := by
          unfold Before at *; omega
        have le : load G p Q j ≤ load G p Q i := by unfold Before at first;omega
        simp [first,last,min_eq_right le,ite_and];split_ifs <;> omega
    simp_rw [fun i j => (both i j).1]
    refine le_trans (b := ∑ i, ∑ j, (b i j + b j i)) ?_
      (sum_le_sum fun i _ => sum_le_sum fun j _ => (both i j).2)
    simp only [sum_add_distrib]
    exact Nat.add_le_add rows (by rw [sum_comm, sum_comm (f := fun i j => b j i)];exact rows)

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
