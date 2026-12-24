-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Reflection.Separation.StickRules
public import RH.Prices.WireGrid.Transfer.OneCharge
public import RH.Prices.Derivation.OpenData
import Mathlib.Tactic.Linarith

/-! For one integer table, any sufficiently cheap list of graded
summands would lower its cap while preserving the other caps. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis ShortFit Filter
open Certified Certified.Watch Certified.FiniteInput Certified.Kit.LocalSheet
open scoped Classical Pointwise
namespace WireCharge
variable {K S X : Type} [Field K] [NumberField K] [TensorHeight.Rows K]
  [Fintype S] [Fintype X] {E : Finset (Obj K Plane × ℝ)} {T : Obj K Plane} {j : ℕ}

/-- If every nonzero summand has nonpositive exponent, the ungraded
sum meets the same norm bound at this place. -/
private theorem ungraded (L : Layout S X) (r u : ℚ) (hr : 0 < r) (hu : u ≤ 1)
    (w : GradedSum K X) (k : ℕ) {t : LocalIndex K} {b : ℝ} (fits : w.Fits t b)
    (free : ∀ y ∈ WireTicket.quotes L r u w k, 0 ≤ y.2) :
    LocalBound t w.value b := by
  induction w generalizing k with
  | atom a e =>
    by_cases h : a = 0
    · rw [h]; exact LocalBound.zero
    have le : 0 ≤ u-1-r*e := free _ (by
      rw [WireTicket.quotes,ite_eq_right h];exact Finset.mem_singleton_self _)
    have nonpos : (e:ℚ) ≤ 0 := by
      by_contra! pos
      linarith only [le,hu,mul_pos hr pos]
    have he : (e:ℝ) ≤ 0 := by exact_mod_cast nonpos
    exact (show LocalBound t a (b+e) from fits).mono (add_le_of_nonpos_right he)
  | join l z hl hz =>
    obtain ⟨⟨v,rfl⟩,ok,ok'⟩ := fits
    rw [WireTicket.quotes] at free
    have a := hl (k+1) ok fun y hy => free y (Finset.mem_union_left _ hy)
    have b := hz (k+1) ok' fun y hy => free y (Finset.mem_union_right _ hy)
    exact fun x => (a x).add (b x)

theorem Single.exclude (tr : Single (allowedKit K))
    (caps : ∀ z ∈ E, z.1 ≠ 0 ∧ ∃ m : ℕ, z.2 = (m:ℝ))
    (bad : ¬ Coupling.Compatible (Coupling.basic (allowedKit K)) (insert (T,(j:ℝ)-1) E))
    (s : S → Plane) (L : Layout S X) (z : X → K)
    (out : T = Obj.map s (Raw.of L z).obj)
    (hn : (Raw.of L z).obj ≠ 0) (hz : IntegralEntries z)
    (u : Places K → ℤ) (hu : ledger u ≤ 0)
    (r : ℚ) (hr : 0 < r) (w : LocalIndex K → GradedSum K X)
    (sum : ∀ t, (w t).value = z) (ok : ∀ t, (w t).Fits t ((read u t:ℤ):ℝ)) :
    ∀ᶠ p in Coupling.basic (allowedKit K), Coupling.Holds E p →
      (∀ t y, y ∈ WireTicket.quotes L r (j-1) (w t) 0 →
        p (Obj.map s y.1)+1/2 ≤ (y.2:ℝ)) → False := by
  have neg := lt_of_le_of_lt ((tax_iff u).mpr hu) (by norm_num : (-1:ℝ)<0)
  by_cases base : 2 ≤ j
  case neg =>
    filter_upwards [Coupling.positive (allowedKit K)] with p pos _ pay
    have loc (t : LocalIndex K) : LocalBound t z ((read u t:ℤ):ℝ) := by
      rw [←sum t]
      have small : (j:ℚ) < 2 := by exact_mod_cast lt_of_not_ge base
      apply ungraded L r ((j:ℚ)-1) hr (by linarith) _ 0 (ok t)
      intro y hy
      exact Rat.cast_nonneg.mp (show (0:ℝ) ≤ y.2 from by linarith [pos (Obj.map s y.1),pay t y hy])
    apply hn
    apply Raw.obj_zero.mpr
    funext x
    apply row_product_zero _ _ (hz x) neg
    · exact (Finset.single_le_sum (f:=fun i => ‖Rows.arch K (z i)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ x)).trans (loc (.inr ()))
    · exact fun v => loc (.inl v) x
  let Q := Finset.univ.biUnion fun t => WireTicket.shifted s (WireTicket.quotes L r (j-1) (w t) 0)
  have good : WireTicket.Sale Q r T (j-1) := by
    rw [out]
    exact .table s _ hz _ neg.le w sum ok (fun t _ ht => Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ t,ht⟩)
  have nz : T ≠ 0 := out ▸ (Obj.map_eq_zero _ _).not.mpr hn
  have hb : 1 ≤ (j:ℚ)-1 := by
    have : 2 ≤ (j:ℚ) := by exact_mod_cast base
    linarith
  have same : (((j:ℚ)-1:ℚ):ℝ) = (j:ℝ)-1 := by simp
  have no := tr Q T r (j-1) hr hb nz (by
    rintro _ mem
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact (Obj.map_eq_zero _ _).not.mpr (WireTicket.live _ _ _ _ _ x hx))
    good E caps (by rwa [same])
  filter_upwards [no] with p cut side pay
  apply cut side
  intro _ mem
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  exact pay t x hx
end WireCharge
end
