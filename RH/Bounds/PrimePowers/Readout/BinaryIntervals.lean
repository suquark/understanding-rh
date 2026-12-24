module
public import RH.Bounds.PrimePowers.Sensors.Mask
public import RH.Primes.Bands.Band
public import RH.Bounds.PrimePowers.Sector.SectorCover

/-! One arithmetic row on each prescribed interval. For an integer with several
bits the row reaches the largest right endpoint used for this integer. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation Primes Real NumberField
open scoped Classical
namespace UniformDigits.BinomialRead

structure Intervals where
  B : Band
  full : B.Fundamental 2
  e : ℕ
  ne : 0 < e
  wide : e ≠ 1 → ∀ k ∈ B.intervals, k.2 = 2*k.1
  v : ℝ
  h : ℝ
  pos : 0 < v
  steep : 2*v ≤ h

namespace Intervals
variable (A : Intervals)
abbrev Key := ↥A.B.intervals

instance key_ne : Nonempty A.Key := by
  obtain ⟨_,hx⟩ := A.full.covers 1 one_pos
  obtain ⟨i,hi,_⟩ := A.B.mem_carrier.mp hx
  exact ⟨⟨i,hi⟩⟩

def l (i : A.Key) := i.val.1
def R (i : A.Key) := (2:ℝ)^(A.e-1)*i.val.2
def a (j : ℕ) (i : A.Key) := (2:ℝ)^j*A.l i
def V := A.v+A.h
def U := A.v-A.h

lemma hpos : 0 < A.h := (mul_pos two_pos A.pos).trans_le A.steep
lemma Vpos : 0 < A.V := add_pos A.pos A.hpos
lemma Uneg : A.U < 0 := sub_neg.mpr (by linarith only [A.pos,A.steep])
lemma left (i : A.Key) : 0 < A.l i := A.B.pos _ i.property
lemma digit (j : ℕ) (i : A.Key) : 0 < A.a j i := mul_pos (by positivity) (A.left i)
lemma width (i : A.Key) : A.l i < A.R i :=
  (A.B.lt _ i.property).trans_le (le_mul_of_one_le_left
    ((A.left i).trans (A.B.lt _ i.property)).le (one_le_pow₀ (by norm_num)))
lemma right (i : A.Key) : 0 < A.R i := (A.left i).trans (A.width i)

lemma joined (e : A.e ≠ 1) (i : A.Key) : A.R i = 2^A.e*A.l i := by
  have := A.ne
  rw [R,A.wide e _ i.property,←mul_assoc,←pow_succ,
    show A.e-1+1=A.e by omega]
  rfl

def tent (j : ℕ) (i : A.Key) : Tent :=
  let l := neg_lt_zero.mpr (mul_pos A.hpos (A.digit j i))
  Tent.straight ⟨A.V,-(A.h*A.a j i)⟩ ⟨A.U,A.h*A.R i⟩
    A.Vpos A.Uneg l (l.trans (mul_pos A.hpos (A.right i)))

@[simp] theorem a_zero (i : A.Key) : A.a 0 i = A.l i := by rw [a,pow_zero,one_mul]

lemma front (j : ℕ) (i : A.Key) (s : ℝ) :
    (A.tent j i).f s = A.V*s - A.h*A.a j i := by
  simp only [tent,Tent.f_straight,Line.mk_apply,sub_eq_add_neg]

lemma back (j : ℕ) (i : A.Key) (s : ℝ) :
    (A.tent j i).g s = A.U*s + A.h*A.R i := by
  simp only [tent,Tent.g_straight,Line.mk_apply]

end Intervals

variable {ι L : Type} [Fintype ι]
def inputs (A : ι → Intervals) (x : ι → L → ℤ) : Sensors (𝓞 ℚ) L where
  I := Σ i, (A i).Key
  tent j := (A j.1).tent 0 j.2
  z j l := (x j.1 l : 𝓞 ℚ)

end UniformDigits.BinomialRead
end
