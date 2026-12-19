import RH.Geometry.Reflection.Length.MirrorCases

/-! Search over a positive length n and a prefix of l finite price conditions. Both the tensor and the diagonal charges use the same readings. -/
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

variable (q : ℕ) [Fact q.Prime] (m N t : ℕ)

def decode (u : ℕ) : ℕ × ℕ := (u.unpair.1+1,u.unpair.2)

def trial (u : ℕ) :=
  let a := decode u
  simultaneous q (sizes q m N t) a.1 a.2

theorem terminates : ∃ u, trial q m N t u = true := by
  have valid : ∀ b ∈ sizes q m N t, 100*q ≤ b ∧ 10^4 ≤ b := by
    intro b hb
    rw [sizes,List.mem_dedup,List.mem_filter,decide_eq_true_eq] at hb
    exact hb.2
  obtain ⟨k,hk,h⟩ := all_sizes _ valid
  obtain ⟨l,h⟩ := (h k hk dvd_rfl).exists
  refine ⟨Nat.pair (k-1) l,?_⟩
  simpa only [trial,decode,Nat.unpair_pair,Nat.sub_add_cancel hk] using h

def first := Nat.find (terminates q m N t)
def answer := decode (first q m N t)
def block := (answer q m N t).1

theorem minimal : trial q m N t (first q m N t) = true ∧
    ∀ i < first q m N t, trial q m N t i = false :=
  ⟨Nat.find_spec (terminates q m N t),
    fun _ h => Bool.eq_false_iff.mpr (Nat.find_min (terminates q m N t) h)⟩

theorem block_pos : 0 < block q m N t := Nat.succ_pos _

theorem accepted :
    let a := answer q m N t
    ∀ b ∈ sizes q m N t, check q b (block q m N t) a.2 = true :=
  List.all_eq_true.mp (minimal q m N t).1

variable {q} {Ω : Type*} {G : Filter Ω} {P : ScaleParams}

theorem block_ok (s : Scale q P) (t : ℕ) (J : Ice G (ZMod q)) :
    DigitNeeds s t (block q s.m s.N t) J := by
  intro d hd u _ hB
  obtain ⟨b,hb,h⟩ := listed s t d hd u hB
  exact result h (accepted q s.m s.N t b hb) J

end ExactPrice.Residue.Room.Length
