module
public import RH.Bounds.Pullback.PullExact
public import RH.Certificates.Detection.RationalAnswers

/-! The raw calculation uses one restriction for a pullback. A join
uses one product and the restriction to its diagonal. All three
requests can be combined with arbitrary arithmetic panels. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
open Filter Real
variable {X Y : Type} (d : Data X) (e : Data X) (ys : Labels Y) (f : Y → X)

def move : List Request :=
  [(table d).request (table (pull d ys f)) f ys]

noncomputable section
def Reads (q : List Request) (u : RawCode → ℝ) : Prop :=
  ∀ r ∈ q.filterMap Request.emit, r.holds 0 u

theorem pass_move (u : RawCode → ℝ) (h : Reads (move d ys f) u) :
    u (table (pull d ys f)).c ≤ u (table d).c := by
  have cert := (table d).emitted _ _ ys (table_exact d) (table_exact _)
    (table_pull d ys f)
  have t := h _ (List.mem_filterMap.mpr ⟨_,List.mem_singleton.mpr rfl,cert⟩)
  exact sub_nonpos.mp ((Test.le_ok ..).mp t)

variable {K : Subfield ℂ} (w : ℚ ≃+* K)
theorem by_trial (Z : Kit K) (q : List Request) :
    ∀ᶠ p in trial Z, Reads q (natPage p ∘ RationalRead.seen w) := by
  induction q with
  | nil => exact Eventually.of_forall (by simp [Reads])
  | cons c q ih =>
    unfold Reads at ih ⊢
    cases h : c.emit with
    | none => simpa only [List.filterMap_cons,h] using ih
    | some v =>
      obtain ⟨t,a,b⟩ := Request.legal w c h
      filter_upwards [trial_ask Z a,ih] with p e k r hr
      simp only [List.filterMap_cons,h,List.mem_cons] at hr
      rcases hr with rfl|hr
      · exact (b _ _).mpr e
      · exact k _ hr

end

end ExactPrice.Pullback
end
