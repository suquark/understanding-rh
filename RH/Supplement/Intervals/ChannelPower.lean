module
public import RH.Supplement.Intervals.ChannelProject
import Mathlib.Tactic.Linarith

/-! Each tested product adds one power. Restriction to a principal
submatrix compares two powers even when the alphabets differ. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.Channel
open Certified.RationalRead.LocalBound.FiniteDemand

variable (e : Line) {j : RationalRead.Job} (p : ↥j.primes)
    {k l : ℕ}

def single : RationalRead.Query j := ⟨(p,.one),rfl⟩

def combine (hk : 0 < k) (hl : 0 < l) : RationalRead.Query j :=
  ⟨(p,.product (word e k) (word e l)),by
    simp only [PrimeRule.check,active e hk,active e hl,Bool.and_self]⟩

def trim (h : k ≤ l) (hk : 0 < k) : RationalRead.Query j :=
  ⟨(p,.kernel (word e l) (word e k) (principal e h)),paid e h hk p.val.val⟩

def powers (hk : 0 < k) (n : ℕ) : List (RationalRead.Query j) :=
  single p :: (List.range n).map (fun i => combine e p (pow_pos hk i) hk)

variable {K : Subfield ℂ} (w : ℚ ≃+* K) (u : Obj K Plane → ℝ)

theorem words (k n : ℕ) : seen w (word e (k^n)) = (seen w (word e k))^n := by
  change seen w (RawLabel.label (sides e) (k^n)) = (seen w (RawLabel.label (sides e) k))^n
  rw [named,named,Raw.edge_pow]
  exact Raw.edge_equiv _ _ _ (@finFunctionFinEquiv k n).symm

def Works (p : ↥j.primes) (ls : List (RationalRead.Query j)) :=
  ∀ t ∈ ls, ∃ H, t.v = p ∧ t.test.loss t.v.val.val H (u ∘ seen w) ≤ 0

theorem many (hk : 0 < k) (n : ℕ) (h : Works w u p (powers e p hk n)) :
    u (seen w (word e (k^n))) = n * u (seen w (word e k)) := by
  induction n with
  | zero =>
    obtain ⟨_,_,b⟩ := h (single p) (List.mem_cons_self ..)
    change |u (seen w gridOne) - 0| ≤ 0 at b
    rw [words,pow_zero,Nat.cast_zero,zero_mul]
    rw [show seen w gridOne = 1 from gridOne_eq w] at b
    exact sub_eq_zero.mp (abs_nonpos_iff.mp b)
  | succ n ih =>
    have r := ih (fun t ht => h t (by
      rcases List.mem_cons.mp ht with rfl | m
      · exact List.mem_cons_self ..
      obtain ⟨a,b,c⟩ := List.mem_map.mp m
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,List.mem_range.mpr
        (Nat.lt_succ_of_lt (List.mem_range.mp b)),c⟩)))
    obtain ⟨_,_,t⟩ := h (combine e p (pow_pos hk n) hk)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩))
    change |u (seen w (gridProduct (word e (k^n)) (word e k))) -
      (u (seen w (word e (k^n))) + u (seen w (word e k)))| ≤ 0 at t
    have id := sub_eq_zero.mp (abs_nonpos_iff.mp t)
    rw [r,show seen w (gridProduct (word e (k^n)) (word e k)) =
      seen w (word e (k^n)) * seen w (word e k) from gridProduct_eq _ _ w,words] at id
    rw [words,pow_succ,id,Nat.cast_succ,add_mul,one_mul]

theorem smaller (h : k ≤ l) (hk : 0 < k) (ok : Works w u p [trim e p h hk]) :
    u (seen w (word e k)) ≤ u (seen w (word e l)) :=
  sub_nonpos.mp (ok _ (List.mem_singleton_self _)).choose_spec.2

end ExactPrice.Payments.Channel
end
