module
public import RH.Prices.Places.Joint.WireBox
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! A sector has one common dilation. Its rounded positions can only
change at finitely many rational half steps. Try the breaks themselves
as well as one point in each open interval, since different coordinates
can meet ties with opposite signs. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch OneTarget
namespace ExactPrice.Pullback.MeshCuts

def nextPoint (s : Finset ℚ) (x : ℚ) : ℚ :=
  let u := s.filter (x < ·)
  if h : u.Nonempty then (x + u.min' h) / 2 else x

def samples (s : Finset ℚ) : List ℚ :=
  (s.sort (· ≤ ·)).flatMap fun x => [x,nextPoint s x]

def Agrees (s : Finset ℚ) (a b : ℝ) :=
  ∀ t ∈ s, ((t:ℝ) ≤ a ↔ t ≤ b) ∧ (a ≤ t ↔ b ≤ t)

lemma representative {s : Finset ℚ} {a : ℝ} {n : ℕ} (zero : 0 ∈ s) (top : (n:ℚ) ∈ s)
    (ha : 0 ≤ a) (hn : a ≤ n) :
    ∃ b ∈ samples s, Agrees s a b := by
  let l := s.filter fun x : ℚ => (x:ℝ) ≤ a
  have hl : l.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨zero,by simpa using ha⟩⟩
  let x := l.max' hl
  obtain ⟨mem,low⟩ := Finset.mem_filter.mp (show x ∈ l from l.max'_mem hl)
  have listed := (Finset.mem_sort (· ≤ ·)).mpr mem
  rcases low.eq_or_lt with e|lt
  · exact ⟨x,List.mem_flatMap.mpr ⟨x,listed,by simp⟩,by rw [e]; intro t _; exact ⟨Iff.rfl,Iff.rfl⟩⟩
  let u := s.filter (x < ·)
  have hu : u.Nonempty := ⟨n,Finset.mem_filter.mpr
    ⟨top,by exact_mod_cast lt.trans_le hn⟩⟩
  let b := nextPoint s x
  have eb : b = (x + u.min' hu) / 2 := by simp only [b,nextPoint,u,dite_eq_left hu]
  have middle : x < b ∧ b < u.min' hu := by
    rw [eb]
    have t := (Finset.mem_filter.mp (show u.min' hu ∈ u from u.min'_mem hu)).2
    constructor <;> linarith
  refine ⟨b,List.mem_flatMap.mpr ⟨x,listed,by simp [b]⟩,?_⟩
  intro t ht
  rcases le_or_gt t x with h|h
  · have e := (show (t:ℝ) ≤ x by exact_mod_cast h).trans_lt lt
    have g : (t:ℝ) < b := by exact_mod_cast h.trans_lt middle.1
    simp only [e.le,g.le,e.not_ge,g.not_ge,and_self]
  · have e : a < t := lt_of_not_ge fun g => h.not_ge
      (l.le_max' t (Finset.mem_filter.mpr ⟨ht,g⟩))
    have r : b < t := middle.2.trans_le (u.min'_le t (Finset.mem_filter.mpr ⟨ht,h⟩))
    have g : (b:ℝ) < t := by exact_mod_cast r
    simp only [e.le,g.le,e.not_ge,g.not_ge,and_self]

def span (n : ℕ) (c : ℚ) : ℤ := (⌈(n:ℚ)*|c|⌉₊ : ℤ) + 2

def breaks (n : ℕ) (c : ℚ) : Finset ℚ :=
  (Finset.Icc (-(span n c)) (span n c)).image fun k : ℤ => ((k:ℚ) + 1/2) / c

lemma same_round {s : Finset ℚ} {a b : ℝ} {n : ℕ} {c : ℚ} (ha : 0 ≤ a) (hn : a ≤ n)
    (sub : breaks n c ⊆ s) (h : Agrees s a b) : round (a*c) = round (b*c) := by
  let k := round (a*c)
  have e := abs_le.mp (abs_sub_round (a*(c:ℝ)))
  have box : |a*(c:ℝ)| ≤ (⌈(n:ℚ)*|c|⌉₊:ℝ) := by
    rw [abs_mul,abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_right hn (abs_nonneg _)).trans
      (by exact_mod_cast Nat.le_ceil ((n:ℚ)*|c|))
  have lo : -(span n c) ≤ k-1 := by
    apply (Int.cast_le (R:=ℝ)).mp
    unfold k span
    push_cast
    linarith only [e.2,(abs_le.mp box).1]
  have hi : k ≤ span n c := by
    apply (Int.cast_le (R:=ℝ)).mp
    unfold k span
    push_cast
    linarith only [e.1,(abs_le.mp box).2]
  have cut (i : ℤ) (l : k-1 ≤ i) (r : i ≤ k) :
      ((i:ℝ)+1/2 ≤ a*c ↔ (i:ℝ)+1/2 ≤ b*c) := by
    have cmp := h _ (sub (Finset.mem_image.mpr
      ⟨i,Finset.mem_Icc.mpr ⟨lo.trans l,r.trans hi⟩,rfl⟩))
    push_cast at cmp
    rcases lt_trichotomy (c:ℝ) 0 with neg|zero|pos
    · rw [← le_div_iff_of_neg neg,← le_div_iff_of_neg neg]
      exact cmp.2
    · simp [zero]
    · rw [← div_le_iff₀ pos,← div_le_iff₀ pos]
      exact cmp.1
  have left := cut (k-1) le_rfl (by omega)
  have right := cut k (by omega) le_rfl
  push_cast at left
  change k = round (b*c)
  rw [round_eq]
  symm
  apply Int.floor_eq_iff.mpr
  have p : (k:ℝ) - 1 + 1/2 ≤ a*c := by unfold k; linarith only [e.1]
  have q : ¬ ((k:ℝ) + 1/2 ≤ a*c) := not_le.mpr (by
    unfold k
    linarith only [sub_half_lt_round (a*(c:ℝ))])
  constructor <;> linarith only [left.mp p,not_le.mp (mt right.mpr q)]


variable {m : ℕ} (g : Fin m → Grid) (n : ℕ)

/-- All possible half-step thresholds. The index n bounds the dilation,
not the coordinates of the unscaled sites. -/
def knots : Finset ℚ :=
  insert 0 (insert (n:ℚ) (Finset.univ.biUnion fun i =>
    Finset.univ.biUnion fun t => breaks n (g i t * (n+1:ℚ))))

def locations (b : ℚ) (i : Fin m) : Grid :=
  fun t => (round (b * (g i t * (n+1:ℚ))) : ℚ)/(n+1:ℚ)

def scales := (samples (knots g n)).filter fun t => decide (0 ≤ t ∧ t ≤ (n:ℚ))

def placements : List (Fin m → Grid) :=
  ((scales g n).map (locations g n)).eraseDups

theorem contains {a : ℝ} (ha : 0 ≤ a) (hn : a ≤ n) :
    (fun i => mesh n (a • Survey.site (g i))) ∈ placements g n := by
  obtain ⟨b,hb,e⟩ := representative (s:=knots g n) (by simp [knots]) (by simp [knots]) ha hn
  have hz : (0:ℝ) ≤ b := by simpa using (e 0 (by simp [knots])).1.mp (by simpa using ha)
  have hi : (b:ℝ) ≤ n := by simpa using (e n (by simp [knots])).2.mp (by simpa using hn)
  have hs : b ∈ scales g n := List.mem_filter.mpr ⟨hb,decide_eq_true (by exact_mod_cast And.intro hz hi)⟩
  refine List.mem_eraseDups.mpr (List.mem_map.mpr ⟨b,hs,?_⟩)
  funext i t
  have sub : breaks n (g i t * (n+1:ℚ)) ⊆ knots g n := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hx⟩⟩))
  have eq := same_round ha hn sub e
  have hq := Rat.round_cast (α:=ℝ) (b * (g i t * (n+1:ℚ)))
  push_cast at eq hq
  change (round (b * (g i t * (n+1:ℚ))) : ℚ)/(n+1:ℚ) =
    (round (a * (g i t:ℝ) * (n+1:ℝ)) : ℚ)/(n+1:ℚ)
  rw [mul_assoc a,eq,hq]

end ExactPrice.Pullback.MeshCuts
end
