-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Fans.BinaryComputeBins
import RH.Digits.Tables.BinaryComputePair
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! The first fan splits the permuted word. Only the selected right
packets form u. Subtracting u leaves the left packets and all three
omitted sectors. The second fan splits Y plus the inverse permutation
of u. Positive ranks in each fan are still free. -/

namespace UniformDigits.BinaryCompute
open Finset

abbrev Word (n : ℕ) := Fin n → ZMod 2
abbrev Core (n : ℕ) := Word n × Equiv.Perm (Fin n)
abbrev Front (v : Params) (n : ℕ) := Fin n → Face v → ZMod 2
abbrev Fronts (v : Params) (n : ℕ) := Bool → Front v n
abbrev Masks (v : Params) (n : ℕ) := Fin n → ZMod (2^v.e)
abbrev Pads (v : Params) (n : ℕ) := Masks v n × (Face v → Masks v n)
abbrev Seed (v : Params) (n : ℕ) := (Core n × Fronts v n) × Pads v n
abbrev Slot (v : Params) := Fin (nx v.B * ny v.B)

instance padsEnum (v : Params) (n : ℕ) : Fintype (Pads v n) :=
  @instFintypeProd _ _ (inferInstanceAs (Fintype (Masks v n))) (inferInstanceAs (Fintype (Face v → Masks v n)))

def indices (v : Params) : Slot v ≃ Lhs v × Rhs v := finProdFinEquiv.symm

def bit (x : ZMod 2) : Bool := decide (x = 1)
def fieldBit (x : Bool) : ZMod 2 := if x then 1 else 0

theorem field_bit : ∀ x : ZMod 2, fieldBit (bit x) = x := by decide +kernel
variable {v : Params} {n : ℕ}

def leaves {X : Type} [AddCommGroup X] {k : ℕ} (x : X) (f : Fin k → X) (a : Fin (k+1)) : X :=
  Fin.cases (x - ∑ i, f i) f a

theorem sum_leaves {X : Type} [AddCommGroup X] {k : ℕ} (x : X) (f : Fin k → X) :
    ∑ a, leaves x f a = x := by
  rw [Fin.sum_univ_succ]
  simp [leaves]

def first (z : Core n) (l : Fin n) := z.1 (z.2.symm l)

def upperWord (v : Params) (n : ℕ) (z : Core n × Front v n) (l : Fin n) : ZMod 2 :=
  ∑ i : Rank v, if high v false i then leaves (first z.1 l) (z.2 l) i else 0

def second (v : Params) (n : ℕ) (z : Core n × Front v n) (l : Fin n) : ZMod 2 :=
  z.1.1 l + upperWord v n z (z.1.2 l)

namespace Seed
variable (s : Seed v n)

def core : Core n := s.1.1
def Y : Word n := s.core.1
def π := s.core.2
def b (l : Fin n) := s.Y (s.π.symm l)
def u : Word n := upperWord v n (s.core, s.1.2 false)
def invU (l : Fin n) := s.u (s.π l)

def operand (pos : Bool) (l : Fin n) : ZMod 2 :=
  if pos then s.Y l + s.invU l else s.b l

def packet (pos : Bool) (l : Fin n) (i : Rank v) :=
  leaves (s.operand pos l) (s.1.2 pos l) i

theorem packet_sum (pos : Bool) (l : Fin n) :
    ∑ i, s.packet pos l i = s.operand pos l := sum_leaves _ _

theorem u_eq (l : Fin n) : s.u l =
    ∑ i : Rank v, if high v false i then s.packet false l i else 0 := rfl

/-- Each ordered pair starts in the selected sector of one fan. -/
def firstRank (v : Params) (pos : Bool) (k : Slot v) : Rank v :=
  if pos then xRank v pos (indices v k).1 else yRank v pos (indices v k).2

def lastRank (v : Params) (pos : Bool) (k : Slot v) : Rank v :=
  if pos then yRank v pos (indices v k).2 else xRank v pos (indices v k).1

def firstBit (l : Fin n) (k : Rank v) : ZMod 2 :=
  if low v true k then s.packet true l k
  else if high v false k then s.packet false l k else 0

theorem firstBit_eq (b : Bool) (k : Slot v) (l : Fin n) :
    s.firstBit l (firstRank v b k) = s.packet b l (firstRank v b k) := by
  cases b
  · have h : high v false (firstRank v false k) := y_high v false _
    rw [firstBit,ite_eq_right (show ¬ low v true _ from high_not_low h),ite_eq_left h]
  · exact ite_eq_left (x_low v true _)

def mask (k : Rank v) : Masks v n :=
  leaves s.2.1 s.2.2 k

theorem mask_sum : ∑ k, s.mask k = s.2.1 := sum_leaves _ _

def pad (k : Rank v) (l : Fin n) : Fin v.Q :=
  ⟨(s.mask k l).val, by
    rw [OneParameters.Input.Q,v.binary]
    exact ZMod.val_lt _⟩

def masked {q : ℕ} (Γ : ℕ) (x : ZMod 2) (a : ZMod q) : ℤ :=
  Γ * (x.val : ℤ) + a.val

def component (l : Fin n) (k : Rank v) : ℤ :=
  masked v.Γ (s.firstBit l k) (s.mask k l)

/-- One integer sum per lane, before reducing modulo Q. -/
def signal (l : Fin n) : ℤ := ∑ k, s.component l k

def start (pos : Bool) (k : Slot v) (l : Fin n) : Start v :=
  (bit (s.packet pos l (firstRank v pos k)), bit (s.packet pos l (lastRank v pos k)),
    s.pad (firstRank v pos k) l)

/-- Prescribe both bits and the first mask of any selected pair at once. -/
def constant (n : ℕ) (z : Start v) : Seed v n :=
  (((fun _ => 0, Equiv.refl _),
     fun pos _ i => fieldBit (if decide (low v pos i.succ) = pos then z.1 else z.2.1)),
    0, fun _ _ => (z.2.2.val : ZMod (2^v.e)))

end Seed

def zeroStart (v : Params) : Start v :=
  (false,false,⟨0,Nat.pow_pos v.q_pos⟩)

def seedZero (v : Params) (n : ℕ) : Seed v n := Seed.constant n (zeroStart v)

end UniformDigits.BinaryCompute
