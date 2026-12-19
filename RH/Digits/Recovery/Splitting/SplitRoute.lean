module
public import RH.Digits.Recovery.Geometry.ExactTips
public import RH.Digits.Recovery.Splitting.Tree
public import Mathlib.Data.Nat.Log

/-! The tree is ordinary data, including the normal used at every
internal node. The back half is a leaf. On the front half, bisect
the current interval of slot indices until one slot remains. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
open ExactSites OAI.NumberTheory.Transcendence.Tensor

inductive Route (n : ℕ) where
  | leaf (i : Bin n)
  | fork (v : Coord) (plus minus : Route n)

namespace Route
variable {n : ℕ}

structure Directions (n : ℕ) where
  axis : Coord
  normal : ℕ → Coord

def Directions.Describes (a : Directions n) (f : Fan n) :=
  point a.axis = f.x ∧ ∀ j : Fin (n+1), point (a.normal j.val) = f.normal j

def frontBin (n : ℕ) : ℕ → Bin n
  | 0 => .low
  | i + 1 => if h : i < n then .mid ⟨i,h⟩ else .high

def front (u : Directions n) : ℕ → ℕ → ℕ → Route n
  | 0, a, _ => .leaf (frontBin n a)
  | d+1, a, b =>
    if a = b then .leaf (frontBin n a) else
    let j := (a+b)/2
    .fork (u.normal j) (front u d (j+1) b) (front u d a j)

def depth (n : ℕ) := Nat.log 2 (n+2) + 1

def full (u : Directions n) : Route n :=
  .fork u.axis (front u (depth n) 0 (n+1)) (.leaf .back)

noncomputable section
open scoped Classical

inductive Valid (f : Fan n) : Route n → Finset Plane → ℕ → ℕ → ℕ → Prop where
  | leaf {path d a} (i : Bin n) (h : f.sides i ⊆ path) (e : slot i = a) :
      Valid f (.leaf i) path d a a
  | fork {path d a b c} {u v : Route n} (m : Coord) (w : Plane)
      (val : point m = w) (ne : w ≠ 0) (lo : a ≤ c) (hi : c < b)
      (plus : Valid f u (insert w path) d (c+1) b)
      (minus : Valid f v (insert (-w) path) d a c) :
      Valid f (.fork m u v) path (d+1) a b

variable {f : Fan n} {u : Directions n}

private theorem one {d a : ℕ} (ha : a ≤ n + 1) (path : Finset Plane)
    (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n+1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n+1), a = j.val → -f.normal j ∈ path) :
    Valid f (.leaf (frontBin n a)) path d (a+1) (a+1) := by
  cases a with
  | zero =>
    refine .leaf .low ?_ rfl
    simpa [sides,Finset.insert_subset_iff,hx] using hi 0 rfl
  | succ a =>
    rw [frontBin]
    split
    · next h =>
      let i : Fin n := ⟨a,h⟩
      refine .leaf (.mid i) ?_ rfl
      simp [sides,Finset.insert_subset_iff,hx,lo i.castSucc rfl,hi i.succ rfl]
    · next h =>
      have eq : a = n := by omega
      subst a
      refine .leaf .high ?_ rfl
      simp [sides,Finset.insert_subset_iff,hx,lo (Fin.last _) rfl]

theorem front_ok (dir : u.Describes f) {d a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n+1) (size : b < a + 2^d)
    (path : Finset Plane) (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n+1), a = j.val+1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n+1), b = j.val → -f.normal j ∈ path) :
    Valid f (front u d a b) path d (a+1) (b+1) := by
  induction d generalizing a b path with
  | zero =>
    have e : a=b := by rw [pow_zero] at size; omega
    subst b
    exact one hb path hx lo hi
  | succ d ih =>
    rw [front]
    split
    · next e => subst b; exact one hb path hx lo hi
    · next e =>
      let j : Fin (n+1) := ⟨(a+b)/2,by omega⟩
      rw [pow_succ] at size
      have mid : j.val = (a+b)/2 := rfl
      refine .fork (c:=j.val+1) _ _ (dir.2 j) (f.normal_ne_zero j) (by omega) (by omega) ?_ ?_
      · refine ih (a:=j.val+1) (by omega) hb (by omega) _ (Finset.mem_insert_of_mem hx)
          ?_ (fun l h => Finset.mem_insert_of_mem (hi l h))
        intro l hl
        rw [show l=j by omega]
        exact Finset.mem_insert_self ..
      · refine ih (a:=a) (b:=j.val) (by omega) (by omega) (by omega) _
          (Finset.mem_insert_of_mem hx) (fun l h => Finset.mem_insert_of_mem (lo l h)) ?_
        intro l hl
        rw [show l=j by omega]
        exact Finset.mem_insert_self ..

theorem full_ok (dir : u.Describes f) :
    Valid f (full u) ∅ (depth n + 1) 0 (n+2) := by
  refine .fork (c:=0) _ _ dir.1 f.x_ne_zero le_rfl (by omega) ?_ ?_
  · have e : n+2 ≤ 2^(depth n) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    refine front_ok dir (Nat.zero_le (n+1)) le_rfl (by omega) _ (by simp) ?_ ?_ <;>
      intros <;> omega
  · exact .leaf .back (by simp [sides]) rfl

end
end Route
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
