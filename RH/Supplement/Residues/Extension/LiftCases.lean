module
public import RH.Supplement.Residues.Extension.LiftProject

/-! The caller can request every integral representative it will use.
All representatives, even with different global charges, are capped together. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open PriceDescent.Named RationalRead

variable {p : ℕ} [Fact p.Prime]

def globalLine (b : Lift p) : Lin (Reading ⊕ Lift p) := .var (.inl (Issue.global b.code))
def value (b : Lift p) : Lin (Reading ⊕ Lift p) := .var (.inr b)
def price (b : Lift p) : Request p :=
  (Test.le .zero (value b)).both (Test.le (value b) (globalLine b))
def tariffs (l : List RawCode) : Request p := Test.all price (l.filterMap (Lift.get p))
def request (l : List RawCode) (t : Request p) : Request p := (tariffs l).both t

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod p} {Ω : Type*} {G : Filter Ω}
    (w : ℚ ≃+* K) (D : Paired Z j ρ G)

theorem cashed (b : Lift p) : Admitted (price b) w D := by
  intro δ h
  filter_upwards [D.cap w b h,D.sheet.nn b.name] with z fee nn
  rw [price,Test.holds,Test.le_ok,Test.le_ok]
  change Amount.zero.val - D.sheet.val z b.name ≤ δ ∧
    D.sheet.val z b.name - (D.old z).H (RationalRead.seen w b.code) ≤ δ
  rw [Amount.val_zero]
  constructor <;> linarith

variable {w D}

theorem both {s t : Request p} (hs : Admitted s w D) (ht : Admitted t w D) :
    Admitted (s.both t) w D := by
  intro δ h
  filter_upwards [hs δ h,ht δ h] with z a b using ⟨a,b⟩

theorem several {I : Type} {f : I → Request p} {l : List I}
    (hs : ∀ i ∈ l, Admitted (f i) w D) : Admitted (Test.all f l) w D := by
  intro δ h
  have a : ∀ᶠ z in G, ∀ i ∈ l, (f i).holds δ
      (Sum.elim (Claim.old w (D.old z)) (D.sheet.val z ∘ Lift.name)) :=
    (eventually_all_finite l.finite_toSet).mpr fun i hi => hs i hi δ h
  exact a.mono fun _ q => (Test.all_ok ..).mpr q

theorem admitted {t : Request p} (ht : Admitted t w D) (l : List RawCode) :
    Admitted (request l t) w D := both (several fun i _ => cashed w D i) ht

end ExactPrice.Residue.Room
end
