module
public import RH.Certificates.Detection.RationalProgram
public import RH.Digits.Residues.Rules.IndexDiagonal
public import RH.Bounds.Demand.GridLaw
public import RH.Digits.Residues.Rules.IndexRestriction
public import RH.Digits.Residues.Rules.IndexProduct
public import RH.Bounds.Cold.IceProbe
public import RH.Certificates.Logarithms.LogLaws
public import RH.Tensor.Cost.Labels

/-! A finite set of price inequalities on the rational plane. Each
variable names a nonzero tensor with entries in the prime field. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} {G : Filter Ω}

abbrev Point (p : ℕ) [Fact p.Prime] := PriceDescent.Live (ZMod p) Plane → ℝ

def multiply (a b : PrimeTable p) : Test (PrimeTable p) :=
  .eq (.var (product a b)) (.plus (.var a) (.var b))

/-- The only metric test is on the three-letter wire. Other alphabets
follow by comparing powers with restrictions. -/
def edgePrice (p : ℕ) [Fact p.Prime] (u : Fin 2 → Grid) (d : ℕ) : Test (PrimeTable p) :=
  RationalOnly.Request.interval u 3 d (Diagonal.labelColumn p u 3)

def fee (p : ℕ) [Fact p.Prime] (c : RawCode) : PrimeTable p :=
  Diagonal.labelColumn p (RawWin.order c).get 2

theorem fee_ok (p : ℕ) [Fact p.Prime] (c : RawCode) :
    (fee p c).name = Ice.header (ZMod p) (sites (support c)) (Fin 2) := by
  exact (Diagonal.identifies_set _ _ _ (RawWin.order_inj c)).trans
    (by rw [Diagonal.points,RawWin.marks_order]; rfl)

/-- The same four entries as in the rational test. The layout determines
all active sites. No enclosing polygon or precision is supplied. -/
def joinRow (p : ℕ) [Fact p.Prime] (c : RawCode)
    (a b : Fin c.n → ZMod p) : Test (PrimeTable p) :=
  if h : a ≠ 0 ∧ b ≠ 0 ∧ a+b ≠ 0 then
    pairTest (column c (a+b) h.2.2) (column c a h.1) (column c b h.2.1) (fee p c)
  else .yes

/-- The product already asks for two nonzero tables. If their ordered
layouts coincide, test their sum on that same layout. Comparison is
syntactic, so it requires neither permutation search nor a real distance. -/
def combine (a b : PrimeTable p) : Test (PrimeTable p) :=
  if h : Job.rawEquiv a.code = Job.rawEquiv b.code then
    let e := congrArg (fun s : Job.Format => s.1) h
    joinRow p a.code a.entries (b.entries ∘ Fin.cast e)
  else .yes

lemma combine_columns (c : RawCode) (a b : Fin c.n → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    combine (column c a ha) (column c b hb) = joinRow p c a b := by
  rw [combine,dite_eq_left (by rfl)]
  rfl

def Reads (x : Point p) (t : Test (PrimeTable p)) :=
  t.holds 0 (x ∘ PrimeTable.name)

variable (J : Ice G (ZMod p))

theorem sound_multiply (a b : PrimeTable p) :
    ∀ᶠ u in G, Reads (J.val u) (multiply a b) := by
  filter_upwards [J.exact.mul a.name b.name] with u h
  simp only [Reads,multiply,Test.eq_ok,Lin.eval,Function.comp_apply,product_ok,h,
    sub_self,abs_zero,le_refl]

end ExactPrice.Residue.Room.Length
end
