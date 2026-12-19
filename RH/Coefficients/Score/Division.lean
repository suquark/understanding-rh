module
public import RH.Coefficients.Payments.SectorWeightRules
public import RH.Coefficients.Payments.SectorComparison
public import RH.Coefficients.Score.Pay
public import RH.Coefficients.Masks.Affine
public import RH.Coefficients.Masks.Read
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel
variable {Ω : Type*} {G : Filter Ω} {R K L X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {D : LocalData R K p} {t : ℝ} {P H : AbsoluteValue K ℝ}

open Score
namespace Comparison
variable {J : Comparison G D t L} [Finite X] {U : J.Space X} {η : Signal R L X} {a : ℝ}

def split (M : Mask) (h : payable D J.P t U.ρ a η) : J.Space (X ⊕ M.Y) where
  T := U.T.mask M η
  ρ := Sum.elim U.ρ (fun _ => a)
  γ := Sum.elim U.γ (fun _ => a)
  valid := by
    rintro (i|i)
    · exact (U.valid i).rename J.scalar.ultra (fun _ => rfl)
    cases i with
    | inl i =>
      exact payable.sub J.scalar.ultra (h.rename J.scalar.ultra (fun _ => rfl))
        (payable.sum J.scalar.ultra (fun _ _ => payable.var _ rfl))
    | inr i => exact payable.var _ rfl

theorem split_eq (M : Mask) (h : payable D J.P t U.ρ a η) (r : ℝ) :
    (split (U:=U) M h).atScale r = (U.atScale r).mask (M.shift (r*a)) η := by
  unfold Weighted.atScale split tilt Bose.mask Bose.addTaps Bose.addRows
  congr 1
  · funext i
    cases i with
    | inl => rfl
    | inr x =>
      change Score.shift (r*a) (M.row x) = M.row x + ⟨0,r*a⟩
      ext <;> simp
  · funext i
    rcases i with i | (i|i)
    · rfl
    · change Score.shift (r*a) (M.head i) = M.head i + ⟨0,r*a⟩
      ext <;> simp
    · change Score.shift (r*a) (M.side i.1 i.2) = M.side i.1 i.2 + ⟨0,r*a⟩
      ext <;> simp

theorem split_into (M : Mask) (h : payable D J.P t U.ρ a η) :
    U.Into (split (U:=U) M h) Sum.inl := by
  refine ⟨fun i => rfl, fun r => ?_⟩
  rw [split_eq]
  exact (U.atScale r).embeds_mask _ _

theorem split_ok (M : Mask) (h : payable D J.P t U.ρ a η) (c : Option M.Y) :
    payable D J.P t (split (U:=U) M h).ρ a (M.share Sum.inr (Signal.rename Sum.inl η) c) := by
  cases c
  · exact payable.sub J.scalar.ultra (h.rename J.scalar.ultra (fun _ => rfl))
      (payable.sum J.scalar.ultra (fun _ _ => payable.var _ rfl))
  · exact payable.var _ rfl

theorem split_clause (M : Mask) (h : payable D J.P t U.ρ a η) (c : Option M.Y) (r : ℝ) :
    ((split (U:=U) M h).atScale r).Tapped (M.share Sum.inr (Signal.rename Sum.inl η) c)
        (M.clause c + PL.const (r*a)) := by
  have he : M.clause c + PL.const (r*a) = (M.shift (r*a)).clause c := by
    ext i; simp
  rw [split_eq,he]
  exact ((U.atScale r).applied_mask (M.shift (r*a)) η).tappedShare c

theorem cancel_free {k : ℝ} {M : Mask} {h : PL} {w : BoseWeight K L X}
    (lo : WeightLower J.hot t) (hi : WeightFree J.cold t)
    (ok : payable D J.P t U.ρ a η)
    (ht : ∀ r, (U.atScale r).Tapped η (h + PL.const (r*a))) (hM : ∀ P, M.profile P < h P)
    (hb : J.Paid (split (U:=U) M ok) (BoseWeight.rename Sum.inl w) k) :
    J.Paid U w k := by
  intro v b hr
  have prior := hb (hr.rename (split_into (U:=U) M ok))
  rw [←map_mul,Gap,split_eq,split_eq] at prior
  apply cancel_value (d:=M.dummy t)
  let θ := D.fraction t
  have pos (r : ℝ) (x : Plane) : (M.shift (r*a)).profile x < (h+PL.const (r*a)) x := by
    simpa using hM x
  have hl := lo (U.atScale 1) (v*w) (M.shift (1*a)) η
  have hh := hi (U.atScale θ) (v*w) (M.shift (θ*a)) (ht θ).read (pos θ 0) (fun x => (pos θ x).le)
  simp only [Mask.dummy,Mask.shift_dummyProfile] at hl hh
  refine hl.trans (prior.trans ?_)
  rw [add_right_comm (J.cold.run (U.atScale _) (v*w))]
  exact add_le_add_left hh _

end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
