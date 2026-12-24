-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Schedule.TermActive
public import RH.Bounds.PrimePowers.Schedule.TermClose
import Mathlib.Tactic.FieldSimp

/-! Use two estimates with the same auxiliary rows. After deleting
the long rows, compare the original short rows at their own scale. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampTerminal
open Activation Graded Gain Primes Panel
variable {K : Subfield ℂ} [NumberField K]
    (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open RampGeo.Split
variable [PrimeBase K] (T U : Sensors (𝓞 ℚ) L) {s : Finset Nat.Primes}
    {M u R Q h e C : ℝ}

private lemma total {P Δ A B : ℝ} (hu : 0 < u) (hp : 0 < P) (hd : 0 < Δ) :
    ((u*(C+(A+B))+(u*16/Δ)/8)/(u*16/Δ) + 0) +
    ((u*(C+A)+(u*16/P)/8)/(u*16/P) + 0) =
      (P+Δ)*(C+A)/16 + Δ*B/16 + 1/4 := by
  field_simp
  ring

set_option maxHeartbeats 1600000 in
theorem schedule {P Δ : ℝ} (hd : 0 < Δ) (gap : Δ < P)
    (old : Shared Z i V S C)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hw : ∀ j l, WidthLE (T.z j l) h) (hv : ∀ j l, WidthLE (U.z j l) h)
    (d : T.I → ℝ) (f : U.I → ℝ)
    (cut : ∀ j, 0 < d j ∧ (T.tent j).f (d j) ≤ (T.tent j).g (d j))
    (cut' : ∀ j, 0 < f j ∧ (U.tent j).f (f j) ≤ (U.tent j).g (f j))
    (row : ∀ j x, x ≤ d j → (T.tent j).g x = (T.tent j).row x)
    (row' : ∀ j x, x ≤ f j → (U.tent j).g x = (U.tent j).row x)
    (hm : M = s.card) (one : 1 ≤ M) (hu : 0 < u)
    (top : ∀ j x, (T.tent j).W x ≤ u*(h+R+exp (-R)+16) + P)
    (peak : ∀ j x, (U.tent j).W x ≤ u*(h+Q+exp (-Q)+16) + Δ)
    (hot : ∀ δ : ℚ, 0 < δ → ∀ᶠ z : ℝ in atTop,
      Scoreable Z i V (S ++ T) s M (u*M) z δ
        (point i V (S ++ T.lower (fun _ => u*(h+R+exp (-R)+16))) z) ∧
      Scoreable Z i V (S ++ (T ++ U)) s M (u*M) z δ
        (point i V (S ++ (T ++ U).lower (Sum.elim (fun _ => u*(h+R+exp (-R)+16))
          (fun _ => u*(h+Q+exp (-Q)+16)))) z)) :
    let Y := S ++ (T ++ U).lower (Sum.elim (fun _ => u*(h+R+exp (-R)+16))
          (fun _ => u*(h+Q+exp (-Q)+16)))
    ∀ᶠ z : ℝ in atTop, Costs (plus Z) (point i V Y z) (point i V S z)
      ((P+Δ)*(C+(∑ j,exp (-R)/d j))/16 + Δ*(∑ j,exp (-Q)/f j)/16 + 1/4) := by
  intro Y
  let a (_ : T.I) := u*(h+R+exp (-R)+16)
  let b (_ : T.I) := u*(h+R+exp (-R))
  let l (_ : U.I) := u*(h+Q+exp (-Q)+16)
  let g (_ : U.I) := u*(h+Q+exp (-Q))
  let val : (T ++ U).I → ℝ := Sum.elim (fun _ => R) (fun _ => Q)
  let ix : (T ++ U).I → ℝ := Sum.elim d f
  have hp := hd.trans gap
  have hs : 0 < (u*16/P)/8 := by positivity
  have hl' : 0 < (u*16/Δ)/8 := by positivity
  have short := active Z i V S T old hh (fun _ => R) (fun _ => hR) hw d cut row hm one hu
    (S ++ T.lower a) (fun δ hδ => (hot δ hδ).mono fun _ h => h.1) hs
  have both := active Z i V S (T ++ U) old hh val (Sum.rec (fun _ => hR) (fun _ => hQ))
    (Sum.rec hw hv) ix (Sum.rec cut cut') (Sum.rec row row') hm one hu Y
    (fun δ hδ => (hot δ hδ).mono fun _ h => h.2) hl'
  have fee : (∑ j, exp (-val j) / ix j) =
      (∑ j, exp (-R)/d j) + (∑ j, exp (-Q)/f j) := by
    rw [Sensors.sum_append]
    rfl
  have joined : (fun j => u * (h + val j + exp (-val j))) = Sum.elim b g := by
    funext j
    cases j <;> rfl
  have diff (x y : ℝ) (hy : 0 < y) : u*(x+16)-u*x = u*16/y*y := by
    rw [div_mul_cancel₀ _ hy.ne']
    ring
  filter_upwards [short,both,eventually_gt_atTop 0] with z payT payV heat
  erw [fee,joined] at payV
  have ha (j) : 0 ≤ a j := by unfold a; positivity
  have hb (j) : 0 ≤ b j := by unfold b; positivity
  have hl (j) : 0 ≤ l j := by unfold l; positivity
  have hg (j) : 0 ≤ g j := by unfold g; positivity
  have first := advance Z i V S (T ++ U) (a:=Sum.elim a l) (b:=Sum.elim b g)
    (Sum.rec ha hl)
    (Sum.rec hb hg)
    heat hd (by positivity : 0 < u*16/Δ)
    (Sum.rec (fun _ => diff _ _ hd) (fun _ => diff _ _ hd)) payV
  have second := advance Z i V S T (a:=a) (b:=b) ha
    hb heat hp (by positivity : 0 < u*16/P)
    (fun _ => diff _ _ hp) payT
  exact ((first.trans (trim_long Z i V S T U (a:=a) (b:=l) heat hd.le peak)).trans
    (second.trans (trim_short Z i V S T (a:=a) heat top))).mono (total hu hp hd).le

end RampTerminal
end
