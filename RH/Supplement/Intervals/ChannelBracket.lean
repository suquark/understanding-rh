module
public import RH.Supplement.Intervals.ChannelPower
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! The lower and upper comparisons are determined by integer
arithmetic. In particular no numerical evaluation of a real logarithm
is needed to decide when two powers agree. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.Channel
open Certified.RationalRead.LocalBound.FiniteDemand

variable (e : Line) {j : RationalRead.Job} (p : ↥j.primes)
    {k : ℕ} (hk : 0 < k) (n : ℕ)

def expo (k n : ℕ) := Nat.log 3 (k^n)
include hk in
lemma below : 3^(expo k n) ≤ k^n := Nat.pow_log_le_self _ (pow_pos hk n).ne'
lemma above : k^n ≤ 3^(expo k n+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _).le

def compare : List (RationalRead.Query j) :=
  powers e p hk n ++ powers e p (by decide : 0 < 3) (expo k n) ++
  powers e p (by decide : 0 < 3) (expo k n + 1) ++
  [trim e p (below hk n) (pow_pos (by decide : 0 < 3) _),
   trim e p (above (k:=k) n) (pow_pos hk n)]

theorem belongs (t : RationalRead.Query j) (h : t ∈ compare e p hk n) : t.v = p := by
  simp only [compare,powers,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,
    or_false] at h
  rcases h with (((((rfl|⟨_,_,rfl⟩)|(rfl|⟨_,_,rfl⟩))|(rfl|⟨_,_,rfl⟩)))|(rfl|rfl)) <;> rfl

variable {K : Subfield ℂ} (w : ℚ ≃+* K) (u : Obj K Plane → ℝ)
theorem bracket (h : Works w u p (compare e p hk n)) :
    let v := u (seen w (word e k))
    let b := u (seen w (word e 3))
    (expo k n:ℝ)*b ≤ n*v ∧ n*v ≤ ((expo k n:ℝ)+1)*b := by
  let t := expo k n
  have a := many e p w u hk n (fun x hx => h x (by
    simp only [compare,List.mem_append]
    exact .inl (.inl (.inl hx))))
  have b := many e p w u (by decide : 0 < 3) t (fun x hx => h x (by
    simp only [compare,List.mem_append]
    exact .inl (.inl (.inr hx))))
  have c := many e p w u (by decide : 0 < 3) (t+1) (fun x hx => h x (by
    simp only [compare,List.mem_append]
    exact .inl (.inr hx)))
  have l := smaller e p w u (below hk n) (pow_pos (by decide : 0 < 3) _) (fun x hx =>
    h x (List.mem_append_right _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp hx)))))
  have r := smaller e p w u (above (k:=k) n) (pow_pos hk n) (fun x hx =>
    h x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
  dsimp only
  rw [← a,← b,← Nat.cast_succ,← c]
  exact ⟨l,r⟩

end ExactPrice.Payments.Channel
end
