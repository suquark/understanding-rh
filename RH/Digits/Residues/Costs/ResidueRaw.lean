module
public import RH.Certificates.Tables.SparsePrime
public import RH.Certificates.Unified.RationalColumns
public import Mathlib.Algebra.Field.ZMod
public import RH.Prices.Places.Projection.Live
public import RH.Certificates.Commands.CodeEqual
public import RH.Certificates.Tables.PageSites
public import RH.Certificates.Tables.CodeGeometry

/-! Integral tables are reduced before identifying prices. A zero
reduction has no finite logarithmic price and is left out. Nonzero
reductions use the same relabelling test as the rational tables. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue

open RationalRead NumberField
variable {p : ℕ} [Fact p.Prime]

def modEntries (p : ℕ) (c : RawCode) (i : Fin c.n) : ZMod p :=
  (c.coeff i).num

structure Lift (p : ℕ) where
  code : RawCode
  integral : integerTarget code = true
  live : modEntries p code ≠ 0

namespace Lift

def get (p : ℕ) [Fact p.Prime] (c : RawCode) : Option (Lift p) :=
  if int : integerTarget c = true then
    if h : modEntries p c ≠ 0 then some ⟨c,int,h⟩ else none
  else none

theorem get_ok (c : RawCode) (u : Lift p) : get p c = some u ↔ c = u.code := by
  constructor
  · unfold get
    split
    · split
      · exact fun h => congrArg Lift.code (Option.some.inj h)
      · simp
    · simp
  · rintro rfl
    unfold get
    rw [dite_eq_left u.integral,dite_eq_left u.live]

/-- The coefficient alphabet is finite. Write each residue as its least
nonnegative integer before reusing the ordinary relabelling test. -/
def residue (a : Lift p) : RawCode :=
  write a.code (fun i => (modEntries p a.code i).val)

noncomputable def name (a : Lift p) : PriceDescent.Live (ZMod p) Plane :=
  PriceDescent.Live.of (a.code.layout.map Survey.site) (modEntries p a.code) a.live

private theorem inject : Function.Injective Survey.site := by
  intro x y h
  funext i
  have e : (x i:ℝ) = (y i:ℝ) := congrArg (fun z : Plane => z i) h
  exact_mod_cast e

private theorem entry (a b : Lift p) (i : Fin a.code.n) (j : Fin b.code.n) :
    a.residue.coeff i = b.residue.coeff j ↔ modEntries p a.code i = modEntries p b.code j := by
  change ((modEntries p a.code i).val : ℚ) = ((modEntries p b.code j).val : ℚ) ↔ _
  rw [Nat.cast_inj,(ZMod.val_injective p).eq_iff]

theorem iso_of_residue (a b : Lift p) : a.residue.isomorphic b.residue ↔ a.name = b.name := by
  rw [RawCode.isomorphic_iff _ _ (RingEquiv.refl ℚ)]
  let u := Raw.of (a.code.layout.map Survey.site) (modEntries p a.code)
  let v := Raw.of (b.code.layout.map Survey.site) (modEntries p b.code)
  constructor
  · rintro ⟨e,h,g⟩
    suffices w : u.Iso v from Subtype.ext (Raw.obj_eq.mpr (.inl w))
    exact ⟨e,fun _ _ _ r s hs => h s (r s hs),fun i => (entry a b i _).mp (g i)⟩
  intro h
  have eq : u.obj = v.obj := congrArg Subtype.val h
  obtain ⟨e,loc,te⟩ := Raw.iso_of eq (Raw.obj_ne.mpr a.live)
  refine ⟨e,?_,fun i => (entry a b i _).mpr (te i)⟩
  intro s i j h
  have r : (a.code.layout.map Survey.site).rel (Survey.site s) i j := by
    intro t et
    rw [inject et]
    exact h
  exact loc (Survey.site s) r s rfl

private theorem sites_eq {a b : Lift p} (h : a.name = b.name) :
    support a.code = support b.code := by
  have e := congrArg (fun x : PriceDescent.Live (ZMod p) Plane => x.val.supp) h
  change (Raw.of (a.code.layout.map Survey.site) (modEntries p a.code)).obj.supp =
    (Raw.of (b.code.layout.map Survey.site) (modEntries p b.code)).obj.supp at e
  rw [Obj.supp_obj (Raw.obj_ne.mpr a.live),Obj.supp_obj (Raw.obj_ne.mpr b.live)] at e
  change (a.code.layout.map Survey.site).supp = (b.code.layout.map Survey.site).supp at e
  rw [Layout.supp_map,Layout.supp_map,Set.image_injective.mpr inject |>.eq_iff] at e
  ext s
  rw [support_iff,support_iff,e]

/-- Identical tables need no search. Different sizes or active sets
exclude any relabelling. Only the remaining pairs need a permutation. -/
def same (a b : Lift p) : Bool :=
  decide (Job.rawEquiv a.residue = Job.rawEquiv b.residue) ||
    (decide (a.code.n = b.code.n) && decide (support a.code = support b.code) &&
      a.residue.relabel b.residue)

theorem same_iff (a b : Lift p) : same a b = true ↔ a.name = b.name := by
  rw [same,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq,Job.rawEquiv.injective.eq_iff,RawCode.relabel_iff]
  constructor
  · rintro (e | ⟨_,h⟩)
    · apply (iso_of_residue a b).mp
      rw [e]
      exact ⟨id,⟨fun _ => rfl,fun i x y h => h i rfl⟩,fun _ _ h => h, fun i => ⟨i,rfl⟩⟩
    exact (iso_of_residue a b).mp h
  intro h
  have t := (iso_of_residue a b).mpr h
  refine .inr ⟨⟨?_,sites_eq h⟩,t⟩
  obtain ⟨f,_,inj,sur⟩ := t
  change a.residue.n = b.residue.n
  simpa only [Fintype.card_fin] using Fintype.card_of_bijective
    (show Function.Bijective f from ⟨fun _ _ => inj _ _,sur⟩)

/-- A residue column is determined by its reduced tensor. The comparison
runs on the finite tables, so it does not require a semantic tensor. -/
def orbit (p : ℕ) [Fact p.Prime] : Setoid (Lift p) where
  r a b := same a b = true
  iseqv := ⟨fun i => (same_iff i i).mpr rfl,fun e => (same_iff _ _).mpr ((same_iff _ _).mp e).symm,
    fun e f => (same_iff _ _).mpr (((same_iff _ _).mp e).trans ((same_iff _ _).mp f))⟩

def Column (p : ℕ) [Fact p.Prime] := Quotient (orbit p)

def column (a : Lift p) : Column p := Quotient.mk (orbit p) a

instance : DecidableEq (Column p) :=
  @Quotient.decidableEq _ (orbit p) fun a b => inferInstanceAs (Decidable (same a b = true))

noncomputable def display : Column p → PriceDescent.Live (ZMod p) Plane :=
  Quotient.lift (s:=orbit p) name fun _ _ h => (same_iff _ _).mp h

theorem faithful : Function.Injective (display (p:=p)) := by
  intro a b
  refine Quotient.inductionOn₂ (s₁:=orbit p) (s₂:=orbit p) a b fun i j h => ?_
  exact Quotient.sound ((same_iff i j).mpr h)

noncomputable def cast (a : Lift p) (i : Fin a.code.n) : 𝓞 ℚ :=
  (a.code.coeff i).num

variable {K : Subfield ℂ} [NumberField K]

theorem reduce (ρ : 𝓞 ℚ →+* ZMod p) (a : Lift p) :
    ρ ∘ a.cast = modEntries p a.code := funext fun _ => map_intCast ρ _

theorem nz (ρ : 𝓞 ℚ →+* ZMod p) (a : Lift p) :
    ρ ∘ a.cast ≠ 0 := (a.reduce ρ).symm ▸ a.live

theorem lower (ρ : 𝓞 ℚ →+* ZMod p) (a : Lift p) :
    PriceDescent.Live.of (a.code.layout.map Survey.site) (ρ ∘ a.cast) (a.nz ρ) = a.name := by
  apply Subtype.ext
  change (Raw.of (a.code.layout.map Survey.site) (ρ ∘ a.cast)).obj =
    (Raw.of (a.code.layout.map Survey.site) (modEntries p a.code)).obj
  rw [reduce]

omit [NumberField K] [Fact p.Prime] in
theorem upper (w : ℚ ≃+* K) (j : 𝓞 ℚ →+* K) (a : Lift p) :
    ticket (a.code.layout.map Survey.site) (j ∘ a.cast) = RationalRead.seen w a.code := by
  have e : j ∘ a.cast = a.code.tensor w := by
    rw [(integer_use w a.integral).2]
    exact funext fun i => map_intCast j _
  rw [e]
  rfl

end Lift
end ExactPrice.Residue
end
