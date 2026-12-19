module
public import RH.Coefficients.FiniteCuts.Tables.Entries
public import RH.Digits.Corrections.Geometry.ClockPitch

/-! Apply the finite cut rules to an integer trace of the actual clock.
All entries used by a trace may be supplied by the same finite table. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
open Activation Activation.LowSensors Primes NumberField Real
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open Clock Clock.Geometry Clock.Arithmetic

namespace Planar.Test

lemma mono {R L X : Type} [CommRing R] {D : Test R L X} {a : ℕ}
    {f : L → R} {F H : Set Plane} (h : D.atLevel a f F) (k : F ⊆ H) :
    D.atLevel a f H := by
  obtain ⟨A,h,f⟩ := h
  exact ⟨_,h,fun t ht z hz => k (f t ht z hz)⟩

end Planar.Test

open Planar

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {E : Type} [Fintype E] [Encodable E] {S : Sensors (𝓞 K) E} {v : FinPlace K}
    {ρ ℓ : ℝ} {rows : RowSet E (𝓞 K)} {p : Params} {γ : 𝓞 K}

def readAt (S : Sensors (𝓞 K) E) (rows : RowSet E (𝓞 K))
    (v : FinPlace K) (ℓ ρ : ℝ) (m i : ℕ) (x : E → 𝓞 K) (F : Set Plane) : Prop :=
  (job (entries S rows v m) ℓ ρ).atLevel i (v.toWhole ∘ x) F

theorem actual_clock (j : Job p γ E) {a : Angles} (ha : a.Exact j.toPitch.frame)
    {walls : (Angles.sheet ha).Bin → Cell}
    (hw : ∀ i P, P ∉ (Angles.sheet ha).fan.inside i → p.Z * ‖P‖ ≤ (walls i).support P)
    {r : E → 𝓞 K}
    (hx : ∀ i, Listed rows j.Ux (j.letter i)) (hy : Listed rows j.Uy j.y)
    {expr : Expr (Angles.sheet ha).Bin (Letter p.B)}
    (correct : IsCorrection p (Angles.sheet ha).time expr)
    (tr : Trace (fun i x => Listed rows (walls i) x) j.letter j.y
      expr (Angles.sheet ha).ends r)
    (hγ : IsUnit (v.toWhole γ))
    (pass : ∃ i, readAt S rows v ℓ ρ p.m 1 (j.low i)
      {P | ¬ (p.a/4 ≤ P 0 ∧ P 0 ≤ 4*p.b)}) :
    readAt S rows v ℓ ρ p.m p.m (γ ^ p.d • (j.bit * j.y) - r) (ending j.toPitch.frame)ᶜ ∧
    readAt S rows v ℓ ρ p.m p.m r (outside j.toPitch.frame)ᶜ := by
  let D := job (entries S rows v p.m) ℓ ρ
  let φ : (E → 𝓞 K) →+* (E → v.whole) :=
    RingHom.pi fun e => v.toWhole.comp (Pi.evalRingHom _ e)
  have map (x : E → 𝓞 K) : φ x = v.toWhole ∘ x := rfl
  have letter (i) : D.atLevel p.m (φ (j.letter i)) {P | j.toPitch.frame.Letter P} := by
    apply Test.mono (at_cell (S:=S) (v:=v) (m:=p.m) (ℓ:=ℓ) (ρ:=ρ) (hx i))
    intro P h
    exact or_iff_not_imp_left.mpr fun no => (j.wx P no).trans (h.trans (by norm_num))
  have anchor : D.atLevel p.m (φ j.y) {P | j.toPitch.frame.Anchor P} := by
    apply Test.mono (at_cell (S:=S) (v:=v) (m:=p.m) (ℓ:=ℓ) (ρ:=ρ) hy)
    intro P h
    exact or_iff_not_imp_left.mpr fun no => (j.wy P no).trans (h.trans (by norm_num))
  have wall (i) (x) (h : Listed rows (walls i) x) :
      D.atLevel p.m (φ x) (safe (Angles.sheet ha) i) := by
    apply Test.mono (at_cell (S:=S) (v:=v) (m:=p.m) (ℓ:=ℓ) (ρ:=ρ) h)
    intro P u
    exact or_iff_not_imp_left.mpr fun no => (hw i P no).trans (u.trans (by norm_num))
  have eq (i) : φ (j.letter (.low i)) - φ (j.letter (.pad i)) = v.toWhole γ • φ (j.letter .bit) := by
    funext e
    change v.toWhole (γ * j.bit e + j.pad i e) - v.toWhole (j.pad i e) =
      v.toWhole γ * v.toWhole (j.bit e)
    rw [map_add,map_mul,add_sub_cancel_right]
  have bit : φ (j.letter .bit) * φ (j.letter .bit) = φ (j.letter .bit) := by
    change φ j.bit * φ j.bit = φ j.bit
    rw [← map_mul,show j.bit*j.bit=j.bit from funext j.bit_idem]
  have take := D.lift ha hγ letter bit eq pass anchor correct (tr.map φ wall)
  have final : φ (γ ^ p.d • (j.bit * j.y) - r) =
      v.toWhole γ ^ p.d • (φ j.bit * φ j.y) - φ r := by
    rw [map_sub,← map_mul]
    funext e
    change v.toWhole (γ ^ p.d * (j.bit * j.y) e) - v.toWhole (r e) =
      v.toWhole γ ^ p.d * v.toWhole ((j.bit * j.y) e) - v.toWhole (r e)
    rw [map_mul,map_pow]
  unfold readAt
  rw [← map,final]
  exact take


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
