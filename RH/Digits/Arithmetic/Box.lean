module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Arithmetic.RatIntegerLine

public import RH.Digits.Arithmetic.Width

/-!
# Counting the rational integers of bounded width

Both the carry and the interpolation argument use ordinary integer intervals.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField Real

noncomputable def ratSegment (a b : ℤ) : Finset (𝓞 ℚ) :=
  (Finset.Ico a b).map Rat.integerIndex.symm.toEmbedding

lemma mem_ratSegment {x : 𝓞 ℚ} {a b : ℤ} :
    x ∈ ratSegment a b ↔ a ≤ Rat.integerIndex x ∧ Rat.integerIndex x < b := by
  simp [ratSegment]

lemma card_ratSegment (a b : ℤ) : (ratSegment a b).card = (b-a).toNat := by
  rw [ratSegment, Finset.card_map, Int.card_Ico]

lemma WidthLE.abs_rat {x : 𝓞 ℚ} {h : ℝ} (hx : WidthLE x h) :
    |(Rat.integerIndex x : ℝ)| ≤ exp h := by
  have he := hx ((Int.castRingHom ℂ).comp Rat.integerIndex.toRingHom)
  change ‖(Rat.integerIndex x : ℂ)‖ ≤ _ at he
  rwa [Complex.norm_intCast] at he

abbrev WidthBox (h : ℝ) := {x : 𝓞 ℚ // WidthLE x h}

private lemma digit_capacity (h : ℝ) :
    Finite (WidthBox h) ∧ (Nat.card (WidthBox h) : ℝ) ≤ 2 * exp h + 1 := by
  let a := ⌊exp h⌋
  let S := ratSegment (-a) (a+1)
  have mem (x : WidthBox h) : x.val ∈ S := by
    have hx : |Rat.integerIndex x| ≤ a := Int.le_floor.mpr (by
      rw [Int.cast_abs]; exact x.property.abs_rat)
    rw [abs_le] at hx
    exact mem_ratSegment.mpr ⟨hx.1,by omega⟩
  let f (x : WidthBox h) : S := ⟨x.val,mem x⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : S => z.val) he)
  refine ⟨Finite.of_injective f hi, ?_⟩
  have ha : 0 ≤ a := Int.floor_nonneg.mpr (exp_pos h).le
  have hc : (S.card : ℤ) = 2 * a + 1 := by dsimp [S]; rw [card_ratSegment]; omega
  have hle : Nat.card (WidthBox h) ≤ S.card := by
    simpa using Nat.card_le_card_of_injective f hi
  have hu : (S.card : ℝ) = 2 * a + 1 := by exact_mod_cast hc
  linarith [Int.floor_le (exp h), (Nat.cast_le (α := ℝ)).mpr hle]

instance {h : ℝ} : Finite (WidthBox h) := (digit_capacity h).1

instance {h : ℝ} : Nonempty (WidthBox h) := ⟨0, WidthLE.zero⟩

lemma log_card_widthBox_le {h : ℝ} (hh : 0 ≤ h) :
    log (Nat.card (WidthBox h)) ≤ h + log 3 := by
  rw [log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos), exp_add, exp_log (by norm_num)]
  exact (digit_capacity h).2.trans (by linarith [add_one_le_exp h])

end OAI.NumberTheory.ExtendedRiemannHypothesis
