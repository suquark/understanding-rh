module
public import RH.Bounds.PrimePowers.High.Repeat
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Sort

/-! A center z is represented by (y,k) with exp(z)^k = y.
The k values are shared within each of the three lists. Numerical
generation uses no real-valued coordinate or price. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

def seedBound (b m : ℕ) : ℕ := b * (m^2 * b^100)
def repeats (A d : ℕ) : ℕ := 160000 * d * A^2
def divisor (A d : ℕ) : ℕ := 16000 * A * d

/-- The reciprocal gain is the integer divisor A d. This ceiling
is computed in the rational field. -/
def initialFactor (A d N : ℕ) : ℕ := 2 ^ ⌈(N:ℚ) / divisor A d⌉₊

def chargeCap (q m b N K : ℕ) : ℕ := m^2*b^60 + N*((m*q+4)*K)
def beginAt (ell b m K U F : ℕ) : ℕ :=
  Nat.log ell (max (2*K*ell) (max (4*b*m*ell) (ell*U*F))) + 1

namespace History
open Real

/-- One exponent k and the radicands in installation order, newest first. -/
structure Roots where
  k : ℕ
  values : List ℚ
  deriving Repr

def Roots.keys (r : Roots) := r.values.toFinset

def Roots.positive (r : Roots) : Prop := 0 < r.k ∧ ∀ y ∈ r.values, 0 < y

/-- Input intervals determine square roots. Sorting the radicands gives
the physical order of the first block, independent of Finset internals. -/
def seed (b m : ℕ) (D : Finset (ℚ × ℚ)) : Roots :=
  ⟨2,(D.image (fun p => p.1*p.2/((m:ℚ)^2*b^100)^2)).sort (· ≤ ·)⟩

def phaseRad (ell n i j : ℕ) : ℚ :=
  (ell:ℚ)^(2*(i%n)+1) / (ell:ℚ)^((2*n)*j)

/-- For each preceding block and lower bound J, return a shift j ≥ J. -/
abbrev Select := Roots → ℕ → ℕ

structure Cursor where
  K : ℕ
  values : List ℚ
  deriving Repr

def Cursor.pool (p : Cursor) (n : ℕ) : Roots := ⟨2*n,p.values⟩

structure Round where
  q : ℕ
  b : ℕ
  m : ℕ
  ell : ℕ
  n : ℕ
  old : ℕ
  F : ℕ
  choose : ℕ → ℕ

def Round.shift (r : Round) (i K : ℕ) : ℕ :=
  r.choose (beginAt r.ell r.b r.m K (chargeCap r.q r.m r.b (r.old+i) K) r.F)

/-- At step i there are old+i previous batches. Updating K requires only
integer arithmetic. The same shift test works on every phase. -/
def Round.run (r : Round) (K : ℕ) : ℕ → Cursor
  | 0 => ⟨K,[]⟩
  | i+1 =>
      let p := r.run K i
      let j := r.shift i p.K
      ⟨max p.K (2*r.ell^j), phaseRad r.ell r.n i j :: p.values⟩

structure Book where
  initial : Roots
  middle : Roots
  last : Roots
  deriving Repr

def clusters (q b m ell n A d : ℕ) (pick : Select) (D : Finset (ℚ × ℚ)) : Book :=
  let T := repeats A d
  let a := seed b m D
  let r : Round := ⟨q,b,m,ell,n,D.card,initialFactor A d D.card,pick a⟩
  let p := r.run (seedBound b m) (T*D.card)
  let u := p.pool n
  let v : Round := ⟨q,b,m,ell,n,D.card+T*D.card,m^4,pick u⟩
  ⟨a,u,((v.run p.K n).pool n)⟩

noncomputable section
def center (k : ℕ) (y : ℚ) := log (y:ℝ) / k

def Roots.centers (r : Roots) := r.keys.image (center r.k)

def Roots.block (r : Roots) (u : Stage) : Block :=
  r.values.map fun y => ⟨u,center r.k y⟩

def Roots.later (r : Roots) (u : Stage) : Hist :=
  r.values.map fun y => [⟨u,center r.k y⟩]

def Book.hist (b : Book) : Hist :=
  b.last.later .third ++ (b.middle.later .second ++ [b.initial.block .first])

def Book.good (b : Book) := b.initial.positive ∧ b.middle.positive ∧ b.last.positive

lemma center_eq {k : ℕ} {y : ℚ} {z : ℝ} (hk : 0 < k) (e : exp z ^ k = y) :
    center k y = z := by
  rw [center,← e,log_pow,log_exp]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma center_pow {k : ℕ} {y : ℚ} (hk : 0 < k) (hy : 0 < y) :
    exp (center k y) ^ k = (y:ℝ) := by
  rw [center,← exp_nat_mul,mul_div_cancel₀ _ (by positivity),exp_log (by exact_mod_cast hy : (0:ℝ)<y)]

lemma Roots.card_keys {r : Roots} (hr : r.positive) : r.centers.card = r.keys.card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  have h (a) (ha : a ∈ r.keys) := center_pow hr.1 (hr.2 a (List.mem_toFinset.mp ha))
  have hp := h x hx
  rw [he,h y hy] at hp
  exact Rat.cast_injective hp.symm

lemma Roots.mem {r : Roots} {z : ℝ} {u : Stage} :
    (Batch.mk u z) ∈ r.block u ↔ z ∈ r.centers := by
  simp [Roots.block,Roots.centers,Roots.keys]

lemma phaseRad_pos {ell : ℕ} (he : 1 < ell) (n i j : ℕ) :
    0 < phaseRad ell n i j := by
  have : 0 < ell := by omega
  unfold phaseRad
  positivity

lemma phase_center {ell n : ℕ} (hell : 1 < ell) (hn : 0 < n) (i j : ℕ) :
    center (2*n) (phaseRad ell n i j) = phase n (log ell) i - j * log ell := by
  have hp : (0:ℝ) < ell := by exact_mod_cast Nat.zero_lt_of_lt hell
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply center_eq (by omega)
  rw [← exp_nat_mul]
  have e : ((2*n:ℕ):ℝ) * (phase n (log ell) i - j * log ell) =
      ((2*(i%n)+1:ℕ):ℝ) * log ell - (((2*n)*j:ℕ):ℝ) * log ell := by
    unfold phase
    push_cast
    field_simp
  rw [e,exp_sub,exp_nat_mul,exp_nat_mul,exp_log hp]
  unfold phaseRad
  push_cast
  rfl

lemma Roots.later_flat (r : Roots) (u : Stage) : (r.later u).flatten = r.block u := by
  rcases r with ⟨k,v⟩
  unfold later block
  induction v with
  | nil => rfl
  | cons a v ih => exact congrArg (List.cons _) ih

lemma Roots.length_block (r : Roots) (u : Stage) : (r.block u).length = r.values.length := by
  simp [block]

lemma Round.length_run (r : Round) (K i : ℕ) : (r.run K i).values.length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [run,ih]

end
end History
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
