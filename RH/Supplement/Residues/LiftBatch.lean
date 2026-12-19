module
public import RH.Supplement.Residues.Extension.LiftProtect

/-! Merge before solving: any prime may occur repeatedly in the input.
Each prime sees all the protected columns of all the other primes. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

abbrev Order := (p : Nat.Primes) × Request p.val

structure Work where
  g : GroundInput
  extra : List RawCode
  jobs : List Order

namespace Work

variable (b : Work) (e : Amount) (p : Nat.Primes)

def sites := (b.jobs.map Sigma.fst).eraseDups
def selected := b.jobs.filterMap fun a => if h : a.1 = p then some (h ▸ a.2) else none
def joint : Request p.val := Test.all id (b.selected p)
def original := sheet (requests b.g) b.g.arithmetic

def labels := b.extra ++ b.original.vars.map Issue.raw ++
  b.sites.flatMap (fun q => (b.joint q).vars.map source)

instance prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem contains (t : Request p.val) :
    t ∈ b.selected p ↔ (⟨p,t⟩ : Order) ∈ b.jobs := by
  rw [selected,List.mem_filterMap]
  constructor
  · rintro ⟨⟨q,y⟩,hq,h⟩
    dsimp only at h
    split at h
    next he =>
      subst q
      exact (Option.some.inj h) ▸ hq
    contradiction
  · intro h
    exact ⟨⟨p,t⟩,h,by simp⟩

theorem listed (t : Request p.val) (h : (⟨p,t⟩ : Order) ∈ b.jobs) : p ∈ b.sites :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)

def test (n : ℕ) := b.sites.all fun p => allowed b.labels (b.joint p) e n

def first (h : ∃ n, b.test e n = true) := Nat.find h

theorem first_ok (h : ∃ n, b.test e n = true) :
    b.test e (b.first e h) = true ∧ ∀ n < b.first e h, b.test e n = false :=
  ⟨Nat.find_spec h,fun _ hn => Bool.eq_false_iff.mpr (Nat.find_min h hn)⟩

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K} (w : ℚ ≃+* K)

def supported (Z : Kit K) : Prop :=
  ∀ p ∈ b.sites, ∃ (j : 𝓞 ℚ →+* K) (ρ : 𝓞 ℚ →+* ZMod p.val)
      (Ω : Type 1) (G : Filter Ω) (D : Paired Z j ρ G),
    ∀ t, (⟨p,t⟩ : Order) ∈ b.jobs → Admitted t w D

theorem stops (he : 0 < e.val) (funds : b.supported w Z) :
    ∀ᶠ n in atTop, b.test e n = true := by
  simp only [test,List.all_eq_true]
  apply (eventually_all_finite b.sites.finite_toSet).mpr
  intro q hq
  obtain ⟨_,_,_,_,D,ok⟩ := funds q hq
  exact enough _ _ _ w D he (several fun t ht => ok t ((contains b q t).mp ht))

end Work
end ExactPrice.Residue.Room
end
