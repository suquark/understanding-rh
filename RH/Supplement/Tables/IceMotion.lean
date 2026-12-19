module
public import RH.Supplement.Residues.LiftRational
public import RH.Certificates.Moves.RawGuard
public import RH.Prices.Places.Family.JMove
import Mathlib.Tactic.Linarith

/-! Rational changes of position on a single finite residue array. -/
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

namespace Motion

variable {p : ℕ} [Fact p.Prime] (a : Lift p) (u : Fin a.code.m → Certified.Watch.Grid)

def place : Lift p := ⟨RawMove.relocate a.code u,a.integral,a.live⟩

theorem place_name :
    (place a u).name = Live.of (a.code.base.map (Survey.site ∘ u)) (modEntries p a.code) a.live := by
  apply Subtype.ext
  change (Raw.of ((a.code.base.map u).map Survey.site) (modEntries p a.code)).obj =
    (Raw.of (a.code.base.map (Survey.site ∘ u)) (modEntries p a.code)).obj
  rw [Layout.map_comp]

def move (q : ℚ) : Request p :=
  let b := value (place a u)
  let cost := Lin.mul q (.log a.code.n)
  .both (.le (value a) (b.plus cost)) (.le b ((value a).plus cost))

def blend (t : ℚ) : Request p :=
  .le (value (place a ((1-t) • a.code.site + t • u)))
    (.plus (.mul (1-t) (value a)) (.mul t (value (place a u))))

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod p} {Ω : Type*} {G : Filter Ω}
    (w : ℚ ≃+* K) (D : Paired Z j ρ G)

theorem shift_ok (q : ℚ) (h : RawMove.close a.code u q = true) :
    Admitted (move a u q) w D := by
  intro δ hd
  have close : ∀ i ∈ a.code.base.supp, dist ((Survey.site ∘ a.code.site) i)
      ((Survey.site ∘ u) i) ≤ q := fun i _ => (RawMove.close_iff a.code u q).mp h i
  filter_upwards [D.sheet.toFamily.move_le a.code.base _ a.live (Survey.site ∘ a.code.site)
      (Survey.site ∘ u) close hd] with z e
  rw [Family.on_live _ _ _ a.live,Family.on_live _ _ _ a.live,
    ←place_name a a.code.site,←place_name a u,Nat.card_fin] at e
  change |D.sheet.val z a.name - D.sheet.val z (place a u).name| ≤ (q:ℝ)*Real.log a.code.n+δ at e
  rw [move,Test.holds,Test.le_ok,Test.le_ok]
  simp only [Lin.eval,Lin.log,Amount.val_nat]
  change D.sheet.val z a.name - (D.sheet.val z (place a u).name + (q:ℝ)*Real.log a.code.n) ≤ δ ∧
    D.sheet.val z (place a u).name - (D.sheet.val z a.name + (q:ℝ)*Real.log a.code.n) ≤ δ
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2]

theorem blend_ok (t : ℚ) (ht : t ∈ Set.Icc (0:ℚ) 1) :
    Admitted (blend a u t) w D := by
  intro δ hd
  have eq : Survey.site ∘ ((1-t) • a.code.site + t • u) =
      (1-(t:ℝ)) • (Survey.site ∘ a.code.site) + (t:ℝ) • (Survey.site ∘ u) := by
    funext i
    simpa [Function.comp_apply] using RawMove.linear_site (1-t) t (a.code.site i) (u i)
  have h : (t:ℝ) ∈ Set.Icc 0 1 := ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩
  filter_upwards [D.sheet.toFamily.convexWithin a.code.base _ a.live (Survey.site ∘ a.code.site)
      (Survey.site ∘ u) h hd] with z e
  rw [←eq,Family.on_live _ _ _ a.live,Family.on_live _ _ _ a.live,Family.on_live _ _ _ a.live,
    ←place_name a _,←place_name a a.code.site,←place_name a u] at e
  rw [blend,Test.le_ok]
  change D.sheet.val z (place a _).name -
    (((1-t:ℚ):ℝ) * D.sheet.val z a.name + (t:ℝ) * D.sheet.val z (place a u).name) ≤ δ
  rw [Rat.cast_sub,Rat.cast_one,sub_le_iff_le_add']
  exact e

attribute [local instance] Work.nf

theorem shifted (p : Nat.Primes) (b : Lift p.val) (v : Fin b.code.m → Certified.Watch.Grid)
    (q : ℚ) (h : RawMove.close b.code v q = true) : Work.trueFor p (move b v q) :=
  shift_ok b v identify (Work.reference p) q h

theorem blended (p : Nat.Primes) (b : Lift p.val) (v : Fin b.code.m → Certified.Watch.Grid)
    (t : ℚ) (h : t ∈ Set.Icc (0:ℚ) 1) : Work.trueFor p (blend b v t) :=
  blend_ok b v identify (Work.reference p) t h

end Motion
end ExactPrice.Residue.Room
end
