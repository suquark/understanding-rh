module
public import RH.Digits.Recovery.High.PlanarRows
public import RH.Digits.Recovery.Geometry.ExactCorner
import RH.Digits.Arithmetic.Width

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
open FiniteCuts Filter NumberField OAI.NumberTheory.Transcendence.Tensor
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} (S : SeedBank K n E)

/-- The bank's guarantee for `o`. `Z` controls how far a shared factor is localized. -/
structure SeenAt (q m C : ℕ) (Z : ℝ) (V : View Plane E) (o : Sig n E (𝓞 K)) :
    Prop where
  M_lower : 1000 * (q : ℝ) ≤ S.M
  M_upper : S.M ≤ (m : ℝ) ^ C
  labels : Nonempty (DigitOrder S.X)
  packets : Nonempty (DigitLabels.Labels S.W)
  card_X : Fintype.card S.X ≤ m ^ C
  card_W : Fintype.card S.W ≤ m ^ C
  sectors (i : S.W) : ClockTriple q S.M (S.Ix (S.key i)) (S.Iy i) (S.Iw i)
  x_exact (i : S.X) : (S.xGrid i).image ExactSites.point = S.xSites i
  slope_exact (i : S.X) : (S.leftQ i:ℝ) = (S.Ix i).lo ∧ (S.rightQ i:ℝ) = (S.Ix i).hi
  y_exact (i : S.W) : (S.yLoQ i:ℝ) = (S.Iy i).lo ∧ (S.yHiQ i:ℝ) = (S.Iy i).hi
  w_exact (i : S.W) : (S.wLoQ i:ℝ) = (S.Iw i).lo ∧ (S.wHiQ i:ℝ) = (S.Iw i).hi
  ix_bound (i : S.X) : (S.Ix i).MBound S.M
  overlap (P : Plane) : Nat.card {i : S.X // (S.Ix i).interior P} ≤ 2
  width_x (i : S.X) (j : Fin n) (e : E) : WidthLE (S.x i j e) (Real.log m ^ C)
  width_y (i : S.W) (j : Fin n) (e : E) : WidthLE (S.y i j e) (Real.log m ^ C)
  holds_x (i : S.X) (j : Fin n) : V.center.HoldsOn (S.Ux i) (S.x i j)
  holds_y (i : S.W) (j : Fin n) : V.center.HoldsOn (S.Uy i) (S.y i j)
  x_wall (i : S.X) (P : Plane) :
    ¬ (S.Ix i).interior P → Z * ‖P‖ ≤ (S.Ux i).support P
  y_wall (i : S.W) (P : Plane) :
    ¬ (S.Iy i).interior P → S.M ^ 10 * ‖P‖ ≤ (S.Uy i).support P
  perm_pos (i : S.W) : V.center.Holds ((1000 : ℝ) • axis) (S.perm i)
  perm_neg (i : S.W) : V.center.Holds ((-1000 : ℝ) • axis) (S.perm i)
  eq : o = ∑ i, scramble (S.perm i) (S.w i)
  agree : ∀ᶠ L in rowLists V (𝓞 K), ∀ (i : S.W) (j : Fin n),
    FromRows L (S.w i j - S.x (S.key i) j * S.y i j) (within (S.Iw i))ᶜ
  localize : ∀ᶠ L in rowLists V (𝓞 K), ∀ (i : S.W) (j : Fin n),
    FromRows L (S.w i j) (elsewhere (S.Iw i))ᶜ

/-- Bank directly after the filtered pulse. -/
abbrev SeenRaw (q m C : ℕ) :=
  S.SeenAt q m C (2 * S.M^10)

/-- Bank to use in the upgrade. -/
abbrev Seen (q m C : ℕ) :=
  S.SeenAt q m C (splitZ m S.M)

end

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {Z : ℝ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}

/-- Pass to larger uniform constant. -/
theorem SeenAt.mono (h : S.SeenAt q m C Z V o) {C' : ℕ}
    (hm : 1 ≤ m) (hl : 1 ≤ Real.log m) (hc : C ≤ C') :
    S.SeenAt q m C' Z V o :=
  { h with
    M_upper := h.M_upper.trans (pow_le_pow_right₀ (by exact_mod_cast hm) hc)
    card_X := h.card_X.trans (pow_le_pow_right₀ hm hc)
    card_W := h.card_W.trans (pow_le_pow_right₀ hm hc)
    width_x i j e := (h.width_x i j e).mono (pow_le_pow_right₀ hl hc)
    width_y i j e := (h.width_y i j e).mono (pow_le_pow_right₀ hl hc) }

/-- Pull the payload along a projection respecting centered views. -/
theorem SeenAt.pull (h : S.SeenAt q m C Z V o)
    {E' : Type} {V' : View Plane E'} {f : E' → E} (hf : V.center.comap f ≤ V'.center) :
    (S.pull f).SeenAt q m C Z V' (fun i ↦ o i ∘ f) :=
  let hf' : V.comap f ≤ V'.center := fun _ _ _ h ↦ (hf h).1
  { h with
    width_x i j e := h.width_x i j _
    width_y i j e := h.width_y i j _
    holds_x i j := (h.holds_x i j).pull hf
    holds_y i j := (h.holds_y i j).pull hf
    perm_pos i := (h.perm_pos i).pull hf
    perm_neg i := (h.perm_neg i).pull hf
    eq := by
      rw [h.eq]
      funext j e
      simp only [Function.comp_apply, Finset.sum_apply]
      rfl
    agree := by
      filter_upwards [listPull f hf' h.agree] with L ctx
      obtain ⟨U,hU,hfL⟩ := ctx
      exact fun i j => (hU i j).pull hfL
    localize := by
      filter_upwards [listPull f hf' h.localize] with L ctx
      obtain ⟨U,hU,hfL⟩ := ctx
      exact fun i j => (hU i j).pull hfL }

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
