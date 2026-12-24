import RH.Digits.Parameters.OnePeriod
import RH.Bounds.Demand.DemandReveal
import Mathlib.Tactic.FieldSimp

/-! Example 36. Bound two computations on the same assignments and apply the
actual vertical estimate. The test does not enter the proof of RH. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window
open Finset Filter Real Flat.Cap PlanarPrice Certified.Watch
open UniformDigits BinaryInitial
open scoped Classical RealInnerProductSpace
namespace WordPrice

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
    (start n H).center.Holds tip (Prod.fst : Input n → (Fin n → ZMod 2)) := by
  have t : (start n H).center.Holds (H • tip) (Prod.fst : Input n → (Fin n → ZMod 2)) :=
    .actual fun _ _ h => h.1.1 (by simp [wordSites])
  have hh' := zero_lt_one.trans_le hh
  have v := (View.holds_zero (start n H) (Prod.fst : Input n → (Fin n → ZMod 2))).segment t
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


abbrev Out (n : ℕ) := Fin n → ZMod 2
abbrev Key (n : ℕ) := Equiv.Perm (Fin n)

def increment (J : Ice G (ZMod 2)) (H : ℝ) (out : Input n → Out n) (u : Ω) :=
  J.center (start n H ⊔ View.copy tip out) u - J.center (start n H) u

/-- Send one common label from the two endpoints. Together with the word
at the midpoint it must determine the requested result in every row. -/
theorem by_label {X : Type} [Finite X] [Nonempty X] (J : Ice G (ZMod 2)) (hh : 1 ≤ H)
    (send : Key n → X) (read : X → Out n → Out n) :
    ∀ᶠ u in G, increment J H (fun a => read (send a.2) a.1) u ≤ log (Nat.card X)/(6*H) := by
  let W := start n H
  let f : Input n → X := fun x => send x.2
  let out : Input n → Out n := fun a => read (send a.2) a.1
  let R := W ⊔ View.copy tip out
  have endsHave : ∀ p ∈ ends H, W.center.Has p f := by
    intro p h x y g
    have sub : p ∈ controller H := by
      simp only [ends,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp [controller,leftSite,rightSite]
    exact congrArg send (g.1.2 sub)
  let U := W ⊔ View.copy tip f
  have here : U.center.Holds tip f :=
    .actual fun _ _ h => h.1.2 rfl
  have both : U.center.Holds tip out :=
    here.map₂ ((base_word hh).mono (View.center_mono le_sup_left)) read
  have free := J.center_sup_copies (s:={tip}) (V:=U) (x:=out)
    (by simpa [View.HoldsOn] using both)
  rw [View.copies_singleton] at free
  have forget : R ≤ U ⊔ View.copy tip out := sup_le_sup_right le_sup_left _
  have cost := mul_le_mul_of_nonneg_right (thin (zero_lt_one.trans_le hh))
    (Real.log_nonneg (show (1:ℝ) ≤ Nat.card X by exact_mod_cast Nat.card_pos))
  rw [one_div,inv_mul_eq_div] at cost
  simp only [increment,J.fixed_center]
  apply J.closed.le
    (f := .sub (.var (PriceDescent.Live.of R.center.layout _ (Ice.center_live R)))
               (.var (PriceDescent.Live.of W.center.layout _ (Ice.center_live W))))
    (g := .fixed (log (Nat.card X)/(6*H)))
  intro δ hd
  filter_upwards [extra J W f endsHave hd,free,J.center_mono forget] with u pay save smaller
  rw [save] at smaller
  change J.center U u ≤ J.center W u + _ + δ at pay
  have result : J.center R u - J.center W u ≤ log (Nat.card X)/(6*H) + δ := by
    linarith only [pay,smaller,cost]
  rw [J.fixed_center,J.fixed_center] at result
  exact result

theorem fixed_word (J : Ice G (ZMod 2)) (y : Out n) :
    ∀ᶠ u in G, increment J 100 (fun a => y ∘ a.2.symm) u ≤ n*log 2/600 := by
  have e := by_label J (by norm_num : (1:ℝ) ≤ 100)
    (fun σ : Key n => y ∘ σ.symm) (fun x _ => x)
  rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin,Nat.cast_pow,Real.log_pow,
    Nat.cast_ofNat,show (6:ℝ)*100 = 600 by norm_num] at e
  exact e

theorem all_words (J : Ice G (ZMod 2)) (n : ℕ) :
    ∀ᶠ u in G, increment J 100 (word n) u ≤ log n.factorial/600 := by
  have e := by_label J (by norm_num : (1:ℝ) ≤ 100)
    (id : Key n → Key n) (fun σ y => y ∘ σ.symm)
  rw [Nat.card_perm,Nat.card_fin,show (6:ℝ)*100 = 600 by norm_num] at e
  exact e

theorem required
    (price : 17/20 * n * log 2 < log n.factorial/600) : 2^510 < n := by
  by_contra! h
  have fac : n.factorial ≤ (2^510)^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left h n)
  have le := Real.log_le_log (show (0:ℝ) < n.factorial by exact_mod_cast Nat.factorial_pos n)
    (show (n.factorial:ℝ) ≤ ((2:ℝ)^510)^n by exact_mod_cast fac)
  rw [Real.log_pow,Real.log_pow] at le
  push_cast at le
  have lim : log n.factorial / 600 ≤ 17/20 * n * log 2 := by
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<600)).mpr
      (le.trans_eq (by ring))
  exact price.not_ge lim

theorem example_36 (J : Ice G (ZMod 2)) {k : ℕ} (hk : 20^6 ≤ k) :
    let l := OnePeriod.count k
    ∀ᶠ u in G, 17/20*l*log 2 < increment J 100 (word l) u ∧
      increment J 100 (word l) u ≤ log l.factorial / 600 ∧ 2^510 < l := by
  intro l
  have h : ((2:ℝ)*10)^6 ≤ k := by norm_num; exact_mod_cast hk
  have hp : 0 < l := by unfold l OnePeriod.count; exact pow_pos (by decide) _
  filter_upwards [OnePeriod.gain J (by norm_num : (3:ℝ) ≤ 10) h, all_words J l] with u a b
  have low : 17/20*l*log 2 < increment J 100 (word l) u := by
    rw [← show (10:ℝ)^2 = 100 by norm_num]
    change (l:ℝ) * (log 2 - 4*log 2/(3*10)) ≤ increment J (10^2) (word l) u at a
    exact lt_of_lt_of_le (by
      have g := mul_lt_mul_of_pos_right (show (17:ℝ)/20 < 13/15 by norm_num)
        (mul_pos (Nat.cast_pos.mpr hp : (0:ℝ)<l) Ice.logTwo)
      convert g using 1 <;> ring) a
  exact ⟨low,b,required (low.trans_le b)⟩

end WordPrice
end

#print axioms WordPrice.fixed_word
#print axioms WordPrice.example_36
