import RH.Geometry.Reflection.Length.MirrorOffer

/-! List the distinct widths. A product of successful periods is used only to prove that some common length will pass. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

open Primes Resonance

def size (m N t j : ℕ) :=
  (if 2*j < N then m^5 else (N-j) + (t+1)) ^ 20

theorem cast_size (m N t j : ℕ) (h : j ≤ N) :
    (size m N t j:ℝ) = (if 2*j < N then (m:ℝ)^5 else N - (j:ℝ) + (t+1:ℝ)) ^ 20 := by
  rw [size,Nat.cast_pow,apply_ite Nat.cast]
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_sub h,Nat.cast_one]

def sizes (q m N t : ℕ) : List ℕ :=
  (((List.range (N-m)).map (fun i => size m N t (m+i))).filter
    (fun b => decide (100*q ≤ b ∧ 10^4 ≤ b))).dedup

def simultaneous (q : ℕ) [Fact q.Prime] (s : List ℕ) (n l : ℕ) :=
  s.all fun b => check q b n l

variable {q : ℕ} [Fact q.Prime] {P : ScaleParams}

omit [Fact q.Prime] in
theorem listed (s : Scale q P) (t : ℕ) (d : Digit s) (hd : d.pad.val = t)
    (u : Params q) (hB : u.B = d.R) :
    ∃ b ∈ sizes q s.m s.N t, (b:ℝ) = u.B := by
  let b := size s.m s.N t d.j
  have eq : (b:ℝ) = u.B := by
    rw [hB,Digit.R,Digit.r,hd,cast_size _ _ _ _ d.lt.le]
    rfl
  have hq := u.q_bound
  have hb := u.B_ge
  rw [←eq] at hq hb
  have ok : 100*q ≤ b ∧ 10^4 ≤ b := by exact_mod_cast And.intro hq hb
  refine ⟨b,?_,eq⟩
  rw [sizes,List.mem_dedup,List.mem_filter,decide_eq_true_eq]
  refine ⟨List.mem_map.mpr ⟨d.j-s.m,List.mem_range.mpr ?_,?_⟩,ok⟩
  · have := d.lt
    have := d.ge
    omega
  rw [Nat.add_sub_of_le d.ge]

theorem one_size (b : ℕ) (h : 100*q ≤ b ∧ 10^4 ≤ b) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n → N ∣ n →
      ∀ᶠ l : ℕ in atTop, check q b n l = true := by
  -- Only the width B determines this test. Using k=q proves it is a
  -- legitimate mirror even if it occurs in the low half of a different scale.
  have hp := (Fact.out : q.Prime).two_le
  let u : Params q := ⟨q,b,hp,hp,⟨1,pow_one _ |>.symm⟩,by exact_mod_cast (show q ≤ b by omega),
    by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  exact eventually_passes (u:=u) (b:=(b:ℚ)) (by simp [u])

theorem all_sizes (s : List ℕ) (h : ∀ b ∈ s, 100*q ≤ b ∧ 10^4 ≤ b) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n → K ∣ n →
      ∀ᶠ l : ℕ in atTop, simultaneous q s n l = true := by
  induction s with
  | nil => exact ⟨1,one_pos,fun _ _ _ => Eventually.of_forall fun _ => rfl⟩
  | cons b s ih =>
    obtain ⟨k,hk,h₁⟩ := one_size b (h _ List.mem_cons_self)
    obtain ⟨j,hj,h₂⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨k*j,Nat.mul_pos hk hj,?_⟩
    intro n hn hn'
    filter_upwards [h₁ n hn ((dvd_mul_right ..).trans hn'),
      h₂ n hn ((dvd_mul_left ..).trans hn')] with l l₁ l₂
    rw [simultaneous,List.all_cons,Bool.and_eq_true]
    exact ⟨l₁,l₂⟩

end ExactPrice.Residue.Room.Length
