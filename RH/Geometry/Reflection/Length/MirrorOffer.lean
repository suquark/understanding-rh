import RH.Geometry.Reflection.Length.MirrorSchedule
import RH.Geometry.Reflection.Length.MirrorBid

/-! The same finite test is sound for every ice family. Its termination proof uses one auxiliary family, fixed independently of the subsequent application. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

open Reflection.Mirror Resonance ExactSites

def printAt (q : ℕ) [Fact q.Prime] (b : ℚ) (n : ℕ) : PrimeTable q :=
  Print.written q n (kin b) (controller b) (by simp [controller])

def check (q : ℕ) [Fact q.Prime] (b : ℚ) (n l : ℕ) : Bool :=
  refuses (printAt q b n) (Budget.bid q n b) l

variable {q : ℕ} [Fact q.Prime] {u : Params q} {b : ℚ}
    {Ω : Type*} {G : Filter Ω}

open scoped Classical
omit [Fact q.Prime] in
lemma off (u : Params q) : revealSite ∉ u.Ssites := by
  intro h
  have a := u.mirrorData.lower _ h
  norm_num [revealSite] at a

lemma printed (e : (b:ℝ) = u.B) (n : ℕ) :
    (printAt q b n).name.val = (rawAfter q n u.Ssites u.Kinsites revealSite).obj := by
  refine (Print.printed q n (kin b) (controller b) (by simp [controller])).trans ?_
  unfold Print.revealed
  rw [show RationalRead.sites (kin b) = _ from kin_spec e,
    show RationalRead.sites (controller b) = _ from controller_spec e]

lemma value (u : Params q) (n : ℕ) (a : PrimeTable q)
    (ha : a.name.val = (rawAfter q n u.Ssites u.Kinsites revealSite).obj)
    (J : Ice G (ZMod q)) :
    ∀ᶠ z in G, J.val z a.name =
      J.center (baseView q n u.Ssites u.Kinsites ⊔ View.copy revealSite permuted) z := by
  filter_upwards [J.center_new (n:=n) (FiniteMirror.shared u.mirrorData) u.zero_mem_Kinsites
    (off u)] with z now
  rwa [←ha, J.score_pos z (nonZeroDivisors.ne_zero a.name.property),
    div_left_inj' Ice.logTwo.ne'] at now

theorem result (e : (b:ℝ) = u.B) {n l : ℕ} (ok : check q b n l = true)
    (J : Ice G (ZMod q)) :
    ∀ᶠ z in G, n * (Real.log q * (mirrorRate - 5 / u.T)) ≤
      J.center (baseView q n u.Ssites u.Kinsites ⊔ View.copy revealSite permuted) z -
      J.center (baseView q n u.Ssites u.Kinsites) z := by
  rw [check] at ok
  filter_upwards [guaranteed ok J,Budget.quoted J e n,
    value u n (printAt q b n) (printed e n) J, J.center_start (n:=n) (FiniteMirror.shared u.mirrorData)
      u.zero_mem_Kinsites] with z win val f initial
  rw [val,f] at win
  rw [le_sub_iff_add_le,initial]
  exact (Budget.meets u n).trans win.le

private abbrev sampleType {X : Type*} (_ : Filter X) := X

theorem eventually_passes (e : (b:ℝ) = u.B) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n → N ∣ n →
      ∀ᶠ l : ℕ in atTop, check q b n l = true := by
  obtain ⟨N,hN,price⟩ := ShortMirror.mirror_length
    (Ω:=sampleType (surface q)) q u.mirrorData
  refine ⟨N,hN,?_⟩
  intro n hn div
  simp only [check]
  refine finite (printAt q b n) _ (Budget.room u hn) (Budget.quoted (iced q) e n) ?_
  filter_upwards [price n hn div (iced q),value u n (printAt q b n) (printed e n) (iced q)] with z good f
  rw [f]
  exact good

end ExactPrice.Residue.Room.Length
