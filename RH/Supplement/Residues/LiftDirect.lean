module
public import RH.Supplement.Residues.LiftRational

/-! Test the actual row before increasing the prefix. This uses neither
a projection of all possible answers nor a test over arbitrary real prices. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

namespace Work
attribute [local instance] nf pb
variable {X : Type}

def obeys (e : Amount) (x : X → Amount) : Test X → Bool
  | .yes => true
  | .no => false
  | .atom f => (f.calcAt x).le e
  | .both a b => obeys e x a && obeys e x b
  | .either a b => obeys e x a || obeys e x b

theorem obeys_iff (e : Amount) (x : X → Amount) (t : Test X) :
    obeys e x t = true ↔ t.holds e.val (read x) := by
  induction t <;> simp_all only [obeys,Test.holds,Bool.and_eq_true,Bool.or_eq_true,
    Amount.le_iff,Lin.correct,Bool.false_eq_true,iff_self]
  rfl

variable (b : Work) (e : Amount) (x : Reading → Amount)

def takes (p : Nat.Primes) : Bool :=
  let v := b.quote e x p
  let l := support b.labels (b.joint p)
  (l.filterMap (Lift.get p.val)).all (fun a => (v a).le (x (.inl a.code))) &&
    obeys e (Sum.elim x v) (b.joint p)

def verify := b.sites.all (b.takes e x)

theorem verify_iff : b.verify e x = true ↔ b.valid e x := by
  have both {Y : Type} (v : Y → Amount) :
      read (Sum.elim x v) = Sum.elim (read x) (read v) := by
    funext k
    cases k <;> rfl
  simp only [verify,valid,List.all_eq_true,takes,Bool.and_eq_true,obeys_iff,both,
    Amount.le_iff,List.mem_filterMap,binding,capped]
  constructor
  · intro h p hp
    exact ⟨uniform_offer _ _ _ _,fun a ha => (h p hp).1 a ⟨_,ha,(Lift.get_ok ..).mpr rfl⟩,
      (h p hp).2⟩
  · intro h p hp
    refine ⟨?_,(h p hp).2.2⟩
    rintro a ⟨c,hc,ha⟩
    exact (h p hp).2.1 a (by rw [← (Lift.get_ok ..).mp ha]; exact hc)

def accepts (n : ℕ) : Bool :=
  match b.result n with
  | some (_,y) => b.verify e y
  | none => false

theorem sufficient {n : ℕ} {l : List Amount} {y : Reading → Amount}
    (ok : b.Successful e n l y) (hit : b.result n = some (l,y)) :
    b.accepts e n = true := by
  simp only [accepts, hit, verify_iff]
  exact ok.groups

theorem halts (d : ℕ) (ok : b.legal) : ∃ n, b.accepts (Grid.rounding d) n = true := by
  obtain ⟨l,y,h,u⟩ := b.answers d ok
  exact ⟨_,b.sufficient _ u h⟩

def index (d : ℕ) (ok : b.legal) := Nat.find (b.halts d ok)
def fast (d : ℕ) (ok : b.legal) := b.result (b.index d ok)

theorem certified_at (n : ℕ) (h : b.accepts e n = true) :
    ∃ l y, b.result n = some (l,y) ∧ b.Successful e n l y := by
  cases hv : Certificate.issue (b.g.grow n) with
  | none => simp [accepts,result,hv] at h
  | some l =>
    simp only [accepts,result,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def,verify_iff] at h
    have hz := Certificate.verified hv
    refine ⟨l,Claim.entry (b.g.grow n) l,by simp [result,hv],hz,rfl,b.protect_raw _ _ h _ ?_ _ ?_,h⟩
    · exact fun i hi => List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem hi))
    · have fit := Certificate.confirmed identify hz
      rw [Claim.read_entry identify]
      unfold fits at fit
      simp only [Test.rename_ok,sheet,Test.holds,Test.all_ok,Issue.series,requests,
        GroundInput.grow,List.filterMap_append,List.mem_append] at fit
      unfold original
      simp only [Claim.old,sheet,Test.rename_ok,Test.holds,Test.all_ok,Issue.series,requests]
      exact ⟨fun x hx => fit.1 x (.inl hx),fun x hx => fit.2 x (.inl hx)⟩

theorem produced_fast (d : ℕ) (ok : b.legal) :
    (∃ l y, b.fast d ok = some (l,y) ∧
        b.Successful (Grid.rounding d) (b.index d ok) l y) ∧
      ∀ n < b.index d ok, b.accepts (Grid.rounding d) n = false :=
  ⟨b.certified_at _ _ (Nat.find_spec (b.halts d ok)),
   fun _ lt => Bool.eq_false_iff.mpr (Nat.find_min (b.halts d ok) lt)⟩

end Work
end ExactPrice.Residue.Room
end
