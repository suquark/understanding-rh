module
public import RH.Coefficients.Net.LabelMask
public import RH.Coefficients.Score.Pay

/-! Mark every new row and power of one mask with the same weight.
At scale zero their intercepts are lowered by that weight, and at
scale one they agree with the original mask. -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper.Weighted
open Score

variable {R K L X : Type} [CommRing R] [Field K]
    {p : ℕ} {D : LocalData R K p} {t : ℝ} {P : AbsoluteValue K ℝ}
    (W : Weighted D P t L X)

private theorem recover (a : ℝ) (b : Pair) :
    Score.shift (1 * a) (b + ⟨0,-a⟩) = b := by
  ext <;> simp

variable (M : Mask) (a : ℝ) (z : Signal R L X)
    (hz : payable D P t W.ρ a z) (hv : IsNonarchimedean P)

def append : Weighted D P t L (X ⊕ M.Y) where
  T := W.T.mask (M.shift (-a)) z
  ρ := Sum.elim W.ρ (fun _ => a)
  γ := Sum.elim W.γ (fun _ => a)
  valid := by
    rintro (i|i)
    · exact (W.valid i).rename hv (fun _ => rfl)
    cases i with
    | inl i =>
      exact payable.sub hv (hz.rename hv (fun _ => rfl))
        (payable.sum hv (fun _ _ => payable.var _ rfl))
    | inr i => exact payable.var _ rfl

theorem append_into : W.Into (W.append M a z hz hv) Sum.inl := by
  refine ⟨fun _ => rfl,fun r => ⟨Sum.inl_injective,le_rfl,fun _ => rfl,fun i => ?_⟩⟩
  exact Taps.tap (T := (W.append M a z hz hv).atScale r) (Sum.inl i)

theorem append_one :
    (W.append M a z hz hv).atScale 1 = (W.atScale 1).mask M z := by
  unfold atScale append tilt Bose.mask Bose.addTaps Bose.addRows
  congr 1
  · funext i
    rcases i with i | y
    · rfl
    · exact recover a (M.row y)
  · funext i
    rcases i with i | (i|i)
    · rfl
    · exact recover a (M.head i)
    · exact recover a (M.side i.1 i.2)

private theorem at_zero : W.atScale 0 = W.T := by
  simp [atScale,tilt]

theorem append_zero :
    (W.append M a z hz hv).atScale 0 = (W.atScale 0).mask (M.shift (-a)) z := by
  rw [at_zero,at_zero]
  rfl

theorem append_part {ι : Type} [Finite ι] [Nonempty ι] {f : ι → PL} {e : ℝ}
    (B : Mask.Label f e) (a : ℝ) (z : Signal R L X)
    (hz : payable D P t W.ρ a z) (hv : IsNonarchimedean P) (j : Option B.M.Y) :
    payable D P t (W.append B.M a z hz hv).ρ a (B.part z j) := by
  cases j with
  | none =>
    exact payable.sub hv (hz.rename hv (fun _ => rfl))
      (payable.sum hv (fun _ _ => payable.var _ rfl))
  | some i => exact payable.var _ rfl

theorem append_group {ι : Type} [Finite ι] [Nonempty ι] {f : ι → PL} {e : ℝ}
    (B : Mask.Label f e) (a : ℝ) (z : Signal R L X)
    (hz : payable D P t W.ρ a z) (hv : IsNonarchimedean P) (i : ι) :
    payable D P t (W.append B.M a z hz hv).ρ a (B.group z i) :=
  payable.sum hv fun j _ => W.append_part B a z hz hv j

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper.Weighted
end
