module
public import RH.Prices.Places.Joint.WireSheet
public import RH.Supplement.Certificates.Sheet.SheetRows

/-! A computable prefix long enough for every entry of a supplied list. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Payments.IssuedLevel

open scoped Certified.RationalRead.Sparse

def geoLimit : List RationalOnly.Request → ℕ
  | [] => 0
  | a :: rest => max (Encodable.encode a + 1) (geoLimit rest)

def horizon (g : GroundInput) := max (geoLimit g.geometry) (Issue.Sheet.stage g.arithmetic)

lemma numbered {rs : List RationalOnly.Request} {N : ℕ} (h : geoLimit rs ≤ N)
    {c : RationalOnly.Request} (e : c ∈ rs) : Encodable.encode c < N := by
  induction rs with
  | nil => cases e
  | cons x xs ih =>
    rw [geoLimit,max_le_iff] at h
    rcases List.mem_cons.mp e with rfl|f
    · exact h.1
    · exact ih h.2 f

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)
  {g : GroundInput} {N : ℕ} {y : Readings K}

theorem contains (h : horizon g ≤ N) (ok : fits w (prefixAt N) y) : fits w g y := by
  rw [fits,Test.rename_ok,sheet,Test.holds] at ok ⊢
  constructor
  · have first := ok.1
    rw [Test.rename_ok,Test.all_ok] at first ⊢
    intro r hr
    obtain ⟨c,hc,hr⟩ := List.mem_filterMap.mp hr
    exact first r (includes hr (numbered (max_le_iff.mp h).1 hc))
  · exact (Test.all_ok ..).mpr fun b hb =>
      Issue.Sheet.issued b (max_le_iff.mp h).2 ok.2 hb

/- The ordinary prefix contains the selected tests with their arithmetic bounds. -/
include w in
theorem at_prefix {l : List Amount} (h : horizon (augment g) ≤ N)
    (ok : Certificate.check (prefixAt N) l = true) :
    Meets g (ExactPrice.read (Certificate.answer (prefixAt N) l)) := by
  rw [Payments.entry w]
  apply meet
  rw [← Test.rename_ok]
  exact contains w h (Certificate.confirmed w ok)

def after (jobs : List RationalRead.Job) (es : List Line) (r : ℕ) (g : GroundInput) :=
  max (horizon (augment g)) (horizon (augment (WireSheet.form jobs es r)))

include w in
theorem both {l : List Amount} {jobs : List RationalRead.Job} {es : List Line} {r : ℕ}
    (h : after jobs es r g ≤ N) (ok : Certificate.check (prefixAt N) l = true) :
    let x := ExactPrice.read (Certificate.answer (prefixAt N) l)
    Meets g x ∧ Meets (WireSheet.form jobs es r) x :=
  ⟨at_prefix w (max_le_iff.mp h).1 ok, at_prefix w (max_le_iff.mp h).2 ok⟩

end ExactPrice.Payments.IssuedLevel
end
