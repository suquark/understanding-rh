module
public import RH.Supplement.Residues.LiftRational
public import RH.Digits.Residues.Rules.IndexWords
public import RH.Digits.Residues.Rules.IndexProduct

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open RationalRead PriceDescent
variable {p : ℕ} [Fact p.Prime]

def tableOf (a : Lift p) : PrimeTable p := column a.code (modEntries p a.code) a.live

lemma tableOf_name (a : Lift p) : (tableOf a).name = a.name := rfl

def takeRep (a : PrimeTable p) := write a.code (fun i => (a.entries i).val)

theorem reduces (a : PrimeTable p) : modEntries p (takeRep a) = a.entries := by
  funext i
  change (↑((↑(a.entries i).val:ℚ).num) : ZMod p) = a.entries i
  rw [show ((↑(a.entries i).val:ℚ).num) = ((a.entries i).val:ℤ) from
    (by generalize (a.entries i).val = m; simp),Int.cast_natCast,ZMod.natCast_zmod_val]

/-- Only the integer endpoint needs representatives for the comparison
against the ground values. -/
def liftOf (a : PrimeTable p) : Lift p :=
  ofIntegral (c:=takeRep a) (by rw [reduces]; exact a.live) (by
    intro i
    change ((↑(a.entries i).val:ℚ)) = ↑((↑(a.entries i).val:ℚ).num)
    generalize (a.entries i).val = m
    simp)

lemma liftOf_name (a : PrimeTable p) : (liftOf a).name = a.name := by
  apply Subtype.ext
  change (Raw.of (a.code.layout.map Survey.site) (modEntries p (takeRep a))).obj = _
  rw [reduces]
  rfl

variable (b c : Lift p)

local instance nf : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance pb : PrimeBase rationals := PrimeBase.of_equiv identify
def times : Request p := Test.eq (value (liftOf (product (tableOf b) (tableOf c)))) ((value b).plus (value c))

theorem multiplied (q : Nat.Primes) (a d : Lift q.val) :
    Work.trueFor q (times a d) := by
  intro δ h
  filter_upwards [(Work.reference q).sheet.laws.mul a.name d.name] with z hz
  rw [times,Test.eq_ok]
  let u := (Work.reference q).sheet.val z
  change |u (liftOf (product (tableOf a) (tableOf d))).name - (u a.name + u d.name)| ≤ δ
  have hm : u (a.name * d.name) = u a.name + u d.name := hz
  rw [liftOf_name,product_ok,tableOf_name,tableOf_name,hm,sub_self,abs_zero]
  exact h.le

end ExactPrice.Residue.Room
end
