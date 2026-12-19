module
public import RH.Coefficients.Phase.Basic
public import RH.Coefficients.Exchange.Defs
public import RH.Coefficients.Exchange.SimpleMask
public import RH.Coefficients.Masks.Affine

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Bose Pressure.Exchange

variable {R K L X ι : Type} [CommRing R] [Field K] {p : ℕ}
    {D : LocalData R K p} {T : Bose R L X}

namespace LocalData

/-- One original signal has one fee and one margin, shared by all its masks. -/
structure Sheet (D : LocalData R K p) (T : Bose R L X)
    (z : Signal R L X) (f g : PL) where
  I : Type
  [finite : Finite I]
  mask : I → SimpleMask
  n : ℕ
  gap : ℝ
  code : Fee
  source : PL
  small : n ≤ p
  positive : 0 < gap
  receipt : T.Receipt p n z source code
  paid : ∀ j P, (mask j).profile P + gap ≤ source P
  low : ∀ j P, (mask j).profile P ≤ max 0 (g P) + n * D.beta
  high : ∀ P, max 0 (g P) < f P → ∃ j, f P ≤ (mask j).profile P

attribute [instance] Sheet.finite

lemma make_sheet [Fact p.Prime] {z : Signal R L X} {f g : PL}
    {n : ℕ} {d B δ : ℝ} (hd : 0 < d)
    (box : ∀ X, 0 < f X → d < X 0 ∧ f X ≤ B)
    (hs : n ≤ p) (hδ : 0 < δ) {l : PL} {fee : Fee} (proof : T.Receipt p n z l fee)
    (cover : ∀ P, max 0 (g P) < f P →
      f P ≤ max 0 (g P) + n * D.beta ∧ f P + δ ≤ l P)
    (s : SimpleMask.Rows) (tests : s.Holds (f ⊓ (l - .const δ))) :
    Nonempty (Sheet D T z f g) := by
  obtain ⟨F,_,hle,hhit⟩ := SimpleMask.from_box hd box s tests
  refine ⟨⟨s.I,F,n,δ,fee,l,hs,hδ,proof,?_,?_,?_⟩⟩
  · exact fun j P => le_sub_iff_add_le.mp ((hle j P).trans (min_le_right ..))
  · intro j P
    refine (hle j P).trans ((min_le_left ..).trans ?_)
    rcases le_or_gt (f P) (max 0 (g P)) with h|h
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) D.beta_pos.le))
    · exact (cover P h).1
  · intro P hp
    exact hhit P (max_lt_iff.mp hp).1 (le_min le_rfl (le_sub_iff_add_le.mpr (cover P hp).2))

noncomputable def account {z : ι → Signal R L X} {f g : ι → PL}
    (q : ∀ i, Sheet D T (z i) (f i) (g i)) :=
  (∑ᶠ j : Σ i, (q i).I, (q j.1).code.eval (q j.1).gap) +
    (∑ᶠ j : Σ i, (q i).I, (1 + 16 / ((q j.1).mask j.2).radius))

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
