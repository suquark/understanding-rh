module
public import RH.Bounds.Lower.DemandCenter
public import RH.Digits.Recovery.PaymentPaired
public import RH.Bounds.Reading.CoverSector
import Mathlib.Tactic.Linarith

/-! The ordinary and binary readings refer to the same masks over the
integers. Fix the finite list before asking for the ordinary upper bounds.
The winning sector may depend on the paired row. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness PriceDescent Window Panel Unified.Observation
open scoped Classical

namespace UniformDigits.BinomialRead
local notation "𝔽" => ZMod 2
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* 𝔽}
    {Ω : Type*} {G : Filter Ω} (D : Paired Z j ρ G)
    {L α : Type} [Finite L] [Fintype α] (V W : View Plane L)
    (M : α → Mask) (x : α → L → 𝓞 ℚ) {t : ℝ} {n : ℕ}

abbrev binaryData (t : ℝ) := ((V.maskBose M x).map ρ).graded t

def binaryRate (t : ℝ) (a : (binaryData (ρ:=ρ) V M x t).LiveTest) (u : Ω) :=
  D.sheet.toFamily.grade (binaryData (ρ:=ρ) V M x t) a u - ∑ i, (M i).dummy t

/-- Keep the price of each original diagonal in the normalization.
The change of columns only needs to recover the labels and these prices. -/
theorem center_costs {C : ℝ}
    (read : showRows G (fun (_ : Unit) => D.sheet.center W) + value G (∑ i, (M i).dummy t) ≤
      D.sheet.toFamily.graded (binaryData (ρ:=ρ) V M x t) + value G C) :
    Costs G (fun (_ : Unit) => D.sheet.center W) (binaryRate D V M x t) C := by
  let c := ∑ i, (M i).dummy t
  have clear := add_le_add_left read (value G (-c))
  rw [add_assoc,←value_add,add_neg_cancel,value_zero,add_zero,
    add_right_comm _ (value G C),Family.graded,add_value] at clear
  exact toCosts.mp clear

/-- Before choosing a row, fix the list of ordinary sectors and witnesses
of nonzero reduction. The two strict bounds use the same copy count and
the same total vectors of row degrees and powers. -/
theorem high_list {b B : ℝ} (hn : 0 < n)
    (lo : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in G,
      (D.old u).H (centerRaw K V).obj + (b + 16*(n:ℝ)) ≤ D.sheet.center W u + ε)
    (read : showRows G (fun (_ : Unit) => D.sheet.center W) + value G (∑ i, (M i).dummy t) ≤
      D.sheet.toFamily.graded (binaryData (ρ:=ρ) V M x t) + value G (B + 1)) :
    ∃ s : Finset (data j V M x t).LiveTest,
      (∀ r ∈ s, ∃ a : (binaryData (ρ:=ρ) V M x t).LiveTest, r.val = a.val) ∧
      ∀ᶠ u in G, ∃ r ∈ s, ∃ a : (binaryData (ρ:=ρ) V M x t).LiveTest,
        r.val = a.val ∧
        13*(n:ℝ) < binaryRate D V M x t a u - ((D.old u).H (centerRaw K V).obj + (b - B)) ∧
        13*(n:ℝ) < rate j V M x t r (D.old u) - ((D.old u).H (centerRaw K V).obj + (b - B)) := by
  have quarter : 0 < (n:ℝ)/4 := by positivity
  obtain ⟨s,hs⟩ := center_costs D V W M x read () _ quarter
  choose lift eq up using same_sector D (V.maskBose M x) t
  refine ⟨s.image lift,?_,?_⟩
  · intro r hr
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨a,eq a⟩
  filter_upwards [lo _ quarter,hs,(eventually_all_finset s).mpr (fun a _ => up a _ quarter)]
    with u high one paired
  obtain ⟨a,ha,le⟩ := one
  refine ⟨lift a,Finset.mem_image_of_mem _ ha,a,eq a,?_⟩
  have pair : binaryRate D V M x t a u ≤ rate j V M x t (lift a) (D.old u) + (n:ℝ)/4 := by
    rw [binaryRate,rate,sub_add_eq_add_sub]
    exact sub_le_sub (paired a ha) le_rfl
  constructor <;> linarith only [high,le,pair,show (1:ℝ) ≤ n by exact_mod_cast hn]

/-- The arithmetic bound is simultaneous on any prescribed finite list. -/
theorem low_list {b B : ℝ} (hn : 0 < n)
    (hi : Costs (plus Z) (rate j V M x t) (fun (_:Unit) u => u.H (centerRaw K V).obj)
      (b - B + (3*(n:ℝ)+1/4))) (s : Finset (data j V M x t).LiveTest) :
    ∀ᶠ u in plus Z, ∀ r ∈ s,
      rate j V M x t r u - (u.H (centerRaw K V).obj + (b - B)) < 4*(n:ℝ) := by
  obtain ⟨_,hs⟩ := hi.finite s (show 0 < (n:ℝ)/4 by positivity)
  filter_upwards [hs] with u hu r hr
  obtain ⟨_,_,le⟩ := hu r hr
  linarith only [le,show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem incompatible [NeBot (plus Z)] (b : ℝ) (B : ℝ → ℝ) (hn : 0 < n)
    (lo : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in G,
      (D.old u).H (centerRaw K V).obj + (b + 16*(n:ℝ)) ≤ D.sheet.center W u + ε)
    (hi : ∀ᶠ t : ℝ in atTop, Costs (plus Z) (rate j V M x t)
      (fun (_:Unit) u => u.H (centerRaw K V).obj) (b - B t + (3*(n:ℝ)+1/4)))
    (read : ∀ᶠ t : ℝ in atTop, showRows G (fun (_ : Unit) => D.sheet.center W) +
        value G (∑ i, (M i).dummy t) ≤
      D.sheet.toFamily.graded (binaryData (ρ:=ρ) V M x t) + value G (B t + 1)) :
    False := by
  obtain ⟨t,upper,readable⟩ := (hi.and read).exists
  obtain ⟨s,_,high⟩ := high_list D V W M x hn lo readable
  have low := low_list V M x hn upper s
  rw [← D.recover,eventually_map] at low
  have live : G.NeBot := (map_neBot_iff D.old).mp (D.recover.symm ▸
    (inferInstance : (plus Z).NeBot))
  obtain ⟨u,⟨r,hr,_,_,_,strict⟩,all⟩ := (high.and low).exists
  linarith only [strict,all r hr,Nat.cast_nonneg (α:=ℝ) n]

end UniformDigits.BinomialRead
end
