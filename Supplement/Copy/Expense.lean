import Supplement.Copy.Dictionary
import RH.Digits.Parameters.OnePeriod
import RH.Bounds.Demand.DemandReveal
import Mathlib.Tactic.FieldSimp

/-! A short index, available at both ends of a segment, can be added just above its midpoint. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window
open Finset Filter Real Flat.Cap PlanarPrice Certified.Watch
open UniformDigits BinaryInitial
open scoped Classical RealInnerProductSpace
namespace Permuted

def leftSite (H : ℝ) : Plane := !₂[-3*H,0]
def rightSite (H : ℝ) : Plane := !₂[3*H,0]
def ends (H : ℝ) : Finset Plane := {leftSite H, rightSite H}

lemma thin {H : ℝ} (hh : 0 < H) :
    Flat.width (ends H ∪ {tip}) - Flat.width (ends H) ≤ 1/(6*H) := by
  have ab : 6*H ≤ dist (leftSite H) (rightSite H) := by
    rw [dist_eq_norm]
    have sq : ‖leftSite H - rightSite H‖^2 = (6*H)^2 := by
      rw [plane_norm_sq]; simp [leftSite,rightSite]; ring
    nlinarith only [sq,norm_nonneg (leftSite H - rightSite H)]
  have upper (a : Plane) (h : a 0 ^ 2 = (3*H)^2) (z : a 1 = 0) :
      dist tip a ≤ 3*H + 1/(6*H) := by
    rw [dist_eq_norm]
    have sq : ‖tip - a‖^2 = (3*H)^2+1 := by
      rw [plane_norm_sq]
      simp [tip,z, h]
    have u : (3*H)^2+1 ≤ (3*H + 1/(6*H))^2 := by
      field_simp
      nlinarith [sq_nonneg H]
    exact le_of_sq_le_sq (sq.trans_le u) (by positivity)
  have left := upper (leftSite H) (by simp [leftSite]) (by simp [leftSite])
  have right := upper (rightSite H) (by simp [rightSite]) (by simp [rightSite])
  rw [union_comm,Finset.singleton_union,ends,width_triangle,width_pair,perim3,dist_comm _ tip]
  linarith only [ab,left,right]

variable {Ω : Type*} {G : Filter Ω} {n : ℕ} {H : ℝ}

lemma base_word (hh : 1 ≤ H) :
    (start n H).center.Holds tip (Prod.fst : Input n → Word n) := by
  have t : (start n H).center.Holds (H • tip) (Prod.fst : Input n → Word n) :=
    .actual fun _ _ h => h.1.1 (by simp [wordSites])
  have hh' := zero_lt_one.trans_le hh
  have v := (View.holds_zero (start n H) (Prod.fst : Input n → Word n)).segment t
    (a:=1-1/H) (b:=1/H) (by rw [sub_nonneg,div_le_iff₀ hh'];simpa using hh)
    (by positivity) (by ring)
  simpa [smul_smul,hh'.ne'] using v

lemma extra {X : Type} [Finite X] [Nonempty X] (J : Ice G (ZMod 2))
    (V : View Plane (Input n)) (x : Input n → X)
    (haveEnds : ∀ i ∈ ends H, V.center.Has i x)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ u in G, J.center (V ⊔ View.copy tip x) u ≤ J.center V u +
      (Flat.width (ends H ∪ {tip}) - Flat.width (ends H))*log (Nat.card X) + δ := by
  have live : V.center.expand (1:Input n → ZMod 2) ≠ 0 :=
    (V.separates_center.expand_eq_zero _).not.mpr one_ne_zero
  filter_upwards [eventually_map.mp (Direct.exposure J.table V.center 1 x (ends H) {tip}
    (insert_nonempty ..) haveEnds live pos)] with u h
  rw [View.copies_singleton,← View.center_sup_left] at h
  rw [← J.score_center,← J.score_center]
  exact h


/-- Same tuple of inputs and the same old observations, varying only the result. -/
def target (σ : Sorting n → Sorting n) (a : Input n) : Word n := act (σ a.2) a.1

theorem cheap_budget (m : ℕ) (J : Ice G (ZMod 2)) (hh : 1 ≤ H)
    (σ : Sorting n → Sorting n) (bound : (univ.image σ).card ≤ 8^m)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ u in G, J.center (start n H ⊔ View.copy tip (target σ)) u -
      J.center (start n H) u ≤ m * log 2 / (2*H) + δ := by
  let C := ↥(univ.image σ)
  let f : Input n → C := fun a => ⟨σ a.2,mem_image_of_mem _ (mem_univ _)⟩
  have : Nonempty C := ⟨f (0,1)⟩
  let W := start n H
  have endsHave : ∀ p ∈ ends H, W.center.Has p f := by
    intro p h x y g
    have sub : p ∈ controller H := by
      simp only [ends,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp [controller,leftSite,rightSite]
    exact Subtype.ext (congrArg σ (g.1.2 sub))
  let U := W ⊔ View.copy tip f
  have here : U.center.Holds tip f :=
    .actual fun _ _ h => h.1.2 rfl
  have both : U.center.Holds tip (target σ) :=
    here.map₂ ((base_word hh).mono (View.center_mono le_sup_left))
      (fun p y => act p.val y)
  have free := J.center_sup_copies (s:={tip}) (V:=U) (x:=target σ)
    (by simpa [View.HoldsOn] using both)
  rw [View.copies_singleton] at free
  have forget : W ⊔ View.copy tip (target σ) ≤ U ⊔ View.copy tip (target σ) :=
    sup_le_sup_right le_sup_left _
  have card : log (Nat.card C) ≤ 3*m*log 2 := by
    have c : Nat.card C ≤ 8^m := by simpa only [C,Nat.card_eq_fintype_card,Fintype.card_coe] using bound
    have cp : 0 < (Nat.card C : ℝ) := by exact_mod_cast Nat.card_pos
    have cm := Real.log_le_log cp (show (Nat.card C : ℝ) ≤ (8:ℝ)^m by exact_mod_cast c)
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow,Real.log_pow] at cm
    push_cast at cm
    linarith only [cm]
  have low := zero_lt_one.trans_le hh
  have nonneg := Real.log_nonneg (show (1:ℝ) ≤ Nat.card C by exact_mod_cast Nat.card_pos)
  have fee := mul_le_mul (thin low) card nonneg (by positivity)
  rw [show 1/(6*H) * (3 * (m:ℝ) * log 2) = m*log 2/(2*H) by field_simp; ring] at fee
  filter_upwards [extra J W f endsHave pos,free,J.center_mono forget] with u pay save smaller
  rw [save] at smaller
  change J.center U u ≤ _ at pay
  change J.center (W ⊔ View.copy tip (target σ)) u - J.center W u ≤ _
  linarith only [pay,smaller,fee]

end Permuted
end
