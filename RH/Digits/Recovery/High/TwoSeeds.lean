module

import RH.Digits.Recovery.Lower.Bank
import Mathlib.NumberTheory.NumberField.Basic
import RH.Digits.Labels.Holds
import RH.Geometry.Width.Cell
import all RH.Digits.Recovery.Splitting.Binary
import all RH.Digits.Recovery.Splitting.Wall
import RH.Tactics.Scl
import RH.Digits.Arithmetic.Width
import RH.Digits.Recovery.Circuits.Square

public import RH.Digits.Recovery.High.Bank
public import RH.Digits.Recovery.High.TurnShared
import all RH.Digits.Recovery.Geometry.ExactCorner

import all RH.Digits.Recovery.Lower.Localize
import RH.Geometry.Width.Generate
public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
open Birth ClockSector NumberField OAI.NumberTheory.Transcendence.Tensor
open scoped Classical RealInnerProductSpace

/-- A common discard cell costs at most the sum of the old two defects. -/
private lemma common_overlap (A₁ A B D₁ D₂ : Cell)
    (hb₁ : B ≤ D₁) (hb₂ : B ≤ D₂) (h₂ : A₁ ≤ D₂) (ha : A₁ ≤ A) :
    B.width + (A₁ ⊔ D₁).width + (A ⊔ D₂).width ≤
      (A ⊔ B).width + D₁.width + D₂.width := by
  rw [← Cell.width_add, ← Cell.width_add, ← Cell.width_add, ← Cell.width_add]
  apply Cell.width_mono
  rw [← Cell.support_le_support]
  intro p
  simp only [Cell.support_add, PL.add_apply, Cell.support_sup, PL.sup_apply]
  have l := Cell.support_mono hb₁ p
  have r := Cell.support_mono hb₂ p
  have s := Cell.support_mono h₂ p
  have t := Cell.support_mono ha p
  have a := le_max_left (A.support p) (B.support p)
  have b := le_max_right (A.support p) (B.support p)
  rcases le_total (A₁.support p) (D₁.support p) with h|h
  · rw [max_eq_right h]
    rcases le_total (A.support p) (D₂.support p) with k|k
    · rw [max_eq_right k]; linarith
    · rw [max_eq_left k]; linarith
  · rw [max_eq_left h]
    rcases le_total (A.support p) (D₂.support p) with k|k
    · rw [max_eq_right k]; linarith
    · rw [max_eq_left k]; linarith

/-- Four points on the two coordinate axes. -/
private def four (r : ℝ) : Finset Plane :=
  let a : Plane := EuclideanSpace.single 0 1
  let b : Plane := perp a
  { (2*r) • a, -((2*r) • a), (2*r) • b, -((2*r) • b) }

private lemma four_printed {M : ℝ} {m : ℚ} (h : (m:ℝ) = M) :
    (fourSites m).image ExactSites.point = four (M^10) := by
  subst M
  let x : ExactSites.Coord := ![1,0]
  let y : ExactSites.Coord := ![0,-1]
  let d : ℚ := 2*m^10
  let a : Plane := EuclideanSpace.single 0 1
  have hx : ExactSites.point x = a := by
    ext i; fin_cases i <;> simp [x,a,ExactSites.point]
  have hy : ExactSites.point y = perp a := by
    ext i; fin_cases i <;> simp [y,a,ExactSites.point,perp]
  change ({d • x, -(d • x), d • y, -(d • y)} : Finset _).image ExactSites.point = _
  simp only [four, Finset.image_insert, Finset.image_singleton, ExactSites.point_neg,
    ExactSites.point_smul, hx, hy, d, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]
  rfl

private lemma four_support {r : ℝ} (hr : 0 ≤ r) (p : Plane) :
    r * ‖p‖ ≤ (Cell.hull (four r)).support p ∧
    (Cell.hull (four r)).support p ≤ (2*r) * ‖p‖ := by
  let a : Plane := EuclideanSpace.single 0 1
  have ha : ‖a‖ = 1 := by simp [a]
  let b := perp a
  have hb : ‖b‖ = 1 := (perp_norm a).trans ha
  have hx := abs_real_inner_le_norm a p
  have hy := abs_real_inner_le_norm b p
  rw [ha,one_mul] at hx
  rw [hb,one_mul] at hy
  have h := norm_le_components p ha.ge
  let D := Cell.hull (four r)
  have lower {a : Plane} (hp : (2*r) • a ∈ four r) (hn : -((2*r) • a) ∈ four r) :
      2*r * |⟪a,p⟫| ≤ D.support p := by
    have hp' := D.inner_le_support (Cell.mem_hull hp) p
    have hn' := D.inner_le_support (Cell.mem_hull hn) p
    rw [real_inner_smul_left] at hp'
    rw [inner_neg_left, real_inner_smul_left] at hn'
    rcases le_total 0 ⟪a,p⟫ with e|e
    · rwa [abs_of_nonneg e]
    · rwa [abs_of_nonpos e, mul_neg]
  have hx' := lower (a:=a) (by simp [four,a]) (by simp [four,a])
  have hy' := lower (a:=b) (by simp [four,b,a]) (by simp [four,b,a])
  constructor
  · change ‖p‖ ≤ |⟪a,p⟫| + |⟪b,p⟫| at h
    change _ ≤ D.support p
    linarith only [mul_le_mul_of_nonneg_left h hr, hx',hy']
  · change (Cell.hull {(2*r) • a, -((2*r) • a), (2*r) • b, -((2*r) • b)}).support p ≤ _
    simp only [Cell.hull_insert,Cell.hull_singleton,Cell.support_sup,PL.sup_apply,
      Cell.support_seg,inner_neg_left,real_inner_smul_left,max_le_iff]
    have h0 : 0 ≤ (2*r) * ‖p‖ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (show 0 ≤ 2*r by positivity)
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 (show 0 ≤ 2*r by positivity)
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (show 0 ≤ 2*r by positivity)
    have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (show 0 ≤ 2*r by positivity)
    rw [mul_neg] at h1 h2
    exact ⟨⟨h3,h0⟩, ⟨neg_le.mp h1, h0⟩, ⟨h4,h0⟩, neg_le.mp h2,h0⟩

private lemma common_defect {Q : ℝ} (q : 0 < Q) (U B : Cell) {u v : Plane}
    (hu : u ≠ 0) (hv : v ≠ 0) (hl : B ≤ U ⊔ wall Q (-u))
    (hr : B ≤ (U ⊔ wall Q u) ⊔ wall Q (-v)) :
    let A := (U ⊔ wall Q u) ⊔ wall Q v
    A.width + B.width - U.width - (A ⊔ B).width ≤ 18 / Q ^ 190 := by
  dsimp only
  have c := common_overlap (U ⊔ wall Q u) ((U ⊔ wall Q u) ⊔ wall Q v) B _ _ hl hr
    le_sup_left le_sup_left
  have l := wall_defect q hu U
  have r := wall_defect q hv (U ⊔ wall Q u)
  dsimp only at l r
  rw [show (18:ℝ) / Q ^ 190 = 9 / Q ^ 190 + 9 / Q ^ 190 by ring]
  linarith only [l,r,c]

/-- One copy of the pad suffices. The retained signal is the representative,
the only other signal is its exact difference from the original integer. -/
private lemma one_cut {K : Type} [Field K] [NumberField K] [IntegralChart K] {T : State} {x : T.E → 𝓞 K} {I : ClockSector}
    {U : Cell} {Q M h : ℝ} (q : 10000 ≤ Q) (hM : 2*M^10 ≤ Q)
    (sites : Finset Plane) (hs : Cell.hull sites = U)
    {L : Finset ExactSites.Coord} (hAq : L.image ExactSites.point = cornerSites I sites Q)
    {M0 : ℚ} (hMq : (M0:ℝ) = M)
    (P : Pad K Q h) (record : Pad.Prints K P x)
    (key : ∀ z, P.integerKey z = chartIntegral K z) {a : ℚ} (scale : (a:ℝ) = Q)
    (w : ∀ p, ¬I.interior p → 2*M^10 * ‖p‖ ≤ U.support p)
    (fit : ∀ e g, x e - P.rep g ∈ P.box) (hx : T.center.HoldsOn U x) :
    IntegerPad.Pass.Exec (S:=T) (shared a M0 L) (chartIntegral K ∘ x) (chartIntegral K)
      (1/Q^160) fun R f z =>
      R.center.HoldsOn (Cell.hull (cornerSites I sites Q)) z ∧
      (∀ e, WidthLE (z e) (h + 1000 * Real.log Q)) ∧
      ∃ B : Cell, R.center.HoldsOn B ((x ∘ f) - z) ∧ ∀ p, M^10 * ‖p‖ ≤ B.support p := by
  have q1 : 1 ≤ Q := by linarith
  let u := line I.lo
  let v := -line I.hi
  have hu : u ≠ 0 := line_ne _
  have hv : v ≠ 0 := neg_ne_zero.mpr (line_ne _)
  let U₁ := U ⊔ wall Q u
  let D₁ := U ⊔ wall Q (-u)
  let D₂ := U₁ ⊔ wall Q (-v)
  let pts := four (M^10)
  let B := U ⊔ Cell.hull pts
  let A := cornerSites I sites Q
  have hA : Cell.hull A = U₁ ⊔ wall Q v := by rw [hull_corner,hs]; rfl
  have hU : U ≤ Cell.hull A := by rw [hA]; exact le_sup_left.trans le_sup_left
  have large {W : Cell} (hUW : U ≤ W) (a : Plane) (ha : a ≠ 0)
      (ha' : ∀ p, I.interior p → 0 < ⟪a,p⟫) (p : Plane) :
      2*M^10 * ‖p‖ ≤ (W ⊔ wall Q (-a) : Cell).support p := by
    by_cases hi : I.interior p
    · have hp : ⟪-a,p⟫ ≤ 0 := by rw [inner_neg_left]; exact neg_nonpos.mpr (ha' _ hi).le
      exact (mul_le_mul_of_nonneg_right hM (norm_nonneg _)).trans
        ((wall_support q1 (neg_ne_zero.mpr ha) hp).trans (Cell.support_mono le_sup_right _))
    · exact (w p hi).trans (Cell.support_mono (hUW.trans le_sup_left) _)
  have small : ∀ p, (Cell.hull pts).support p ≤ 2*M^10 * ‖p‖ :=
    fun p => (four_support (by positivity) p).2
  have ball : ∀ p, M^10 * ‖p‖ ≤ B.support p :=
    fun p => (four_support (by positivity) p).1.trans (Cell.support_mono le_sup_right p)
  have h₁ : B ≤ D₁ :=
    sup_le le_sup_left ((Cell.support_le_support _ _).mp fun p =>
      (small p).trans (large le_rfl u hu (fun _ hi => (inside_lines.mp hi).1) p))
  have h₂ : B ≤ D₂ :=
    sup_le (le_sup_left.trans le_sup_left) ((Cell.support_le_support _ _).mp fun p =>
      (small p).trans (large le_sup_left v hv (fun _ hi => (inside_lines.mp hi).2) p))
  let G := gadget P x A pts
  have paid : Born (.fresh T G) (1/Q^160) := by
    refine split_cost P x A pts record scale ⟨_,hAq⟩ ⟨_,four_printed hMq⟩ q U hU hx fit ?_ ?_
    · exact (sub_le_sub (Cell.width_mono h₁) le_rfl).trans (wall_width q1 (neg_ne_zero.mpr hu) U)
    · rw [Cell.hull_union,hA]
      have z : (U₁ ⊔ wall Q v) ⊔ Cell.hull pts = (U₁ ⊔ wall Q v) ⊔ B := by
        unfold B
        rw [← sup_assoc, sup_eq_left.mpr (show U ≤ U₁ ⊔ wall Q v from le_sup_left.trans le_sup_left)]
      rw [z]
      exact common_defect (by linarith) U B hu hv h₁ h₂
  let a (z : T.E × P.G) := P.rep z.2
  have ha : (T.fresh G).center.HoldsOn (Cell.hull A) a :=
    View.holdsOn_hull_iff.mpr fun _ h =>
      View.Holds.actual fun _ _ hz => congrArg P.rep (hz.1.2.1 h)
  have hb : (T.fresh G).center.HoldsOn B (fun z : T.E × P.G => x z.1 - P.rep z.2) := by
    have hx' : (T.fresh G).center.HoldsOn U (fun z : T.E × P.G => x z.1) :=
      hx.pull (Hom.fresh T G).map
    exact View.holdsOn_sup_iff.mpr ⟨hx'.map₂ (ha.subset hU) (· - ·),
      View.holdsOn_hull_iff.mpr fun _ h => View.Holds.actual fun _ _ hz => hz.1.2.2 h⟩
  refine ⟨T.fresh G, .fresh T G, paid, a, ?_, ?_⟩
  · intro R f
    exact ⟨ha.pull f.map, fun _ => P.rep_width _, B, hb.pull f.map, ball⟩
  intro Y d v t view read
  obtain ⟨u,ok,f,val⟩ := IntegerPad.gate_ok d view t x read P record key scale hAq (four_printed hMq)
  exact ⟨u,ok,f,fun e => congrArg Prod.fst (val e)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Birth NumberField ClockSector Filter

variable {K : Type} [Field K] [NumberField K] {n C : ℕ}

namespace SeedBank

/-- Choose a single free label for both walls of a shared integer. -/
theorem observed_one_cut [IntegralChart K] {S : State} {q m : ℕ}
    {o : Sig n S.E (𝓞 K)} {bank : SeedBank K n S.E}
    {X W E : Type} (a : Sheet X W E n) (d : DigitLabels.Data E)
    (u : S.E ≃ E) (i : X ≃ bank.X) (j : W ≃ bank.W)
    (link : a.Links bank u i j) (view : Fan.IntegerPad.Displays d u S.view)
    (h : bank.SeenRaw q m C S.view o)
    (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ m) (hl : 1 ≤ Real.log m)
    {B : ℝ} (sp : ∀ {h}, 0 ≤ h → h ≤ B^4 →
      ∀ {E : Type} [Finite E] (x : E → 𝓞 K), (∀ e, WidthLE (x e) h) →
        ∃ P : Fan.Pad K B h, (∀ e g, x e - P.rep g ∈ P.box) ∧ Fan.Pad.Prints K P x ∧
          (∀ z, P.integerKey z = chartIntegral K z))
    (hB : 10000 ≤ B)
    (bound : splitZ m bank.M ≤ B)
    {H : ℝ} (hl0 : 0 ≤ H) (hw : H ≤ B)
    (hx : ∀ i j e, WidthLE (bank.x i j e) H)
    (hc : H + 1000 * Real.log B ≤ Real.log m ^ (C + 2))
    {Bq : ℚ} (hBQ : (Bq:ℝ) = B) {Mq : ℚ} (hMQ : (Mq:ℝ) = bank.M) :
    ∃ (T : State) (f : Hom S T), Born f (n * ((Fintype.card bank.X : ℝ) * (1 / B^160))) ∧
      ∃ b : SeedBank K n T.E, b.M = bank.M ∧ b.Seen q m (C + 2) T.view (fun l ↦ o l ∘ f) ∧
        let t := a.splitAll Bq Mq d
        ∃ (v : T.E ≃ t.E) (x : X ≃ b.X) (w : W ≃ b.W),
          Fan.IntegerPad.Displays t.data v T.view ∧ (∀ e, t.old (v e) = u (f e)) ∧
          (a.update Bq t).Links b v x w := by
  have h1 : 1 ≤ B := by linarith
  have hM : 2 * bank.M^10 ≤ B := by
    have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hm₂ : 2 ≤ bank.M := by linarith [h.M_lower]
    have hm₃ : 1 ≤ bank.M := by linarith
    calc
      _ ≤ bank.M * bank.M^10 := by gcongr
      _ = bank.M^11 := by ring
      _ ≤ bank.M^60 := pow_le_pow_right₀ hm₃ (by decide)
      _ ≤ splitZ m bank.M := pow_le_pow_left₀ (by linarith)
        (le_mul_of_one_le_left (by linarith) hm₁) _
      _ ≤ B := bound
  have h4 : H ≤ B^4 := hw.trans (le_self_pow₀ h1 (by decide))
  let xy (i : bank.X) := ExactSites.corners (bank.leftQ i) (bank.rightQ i) Bq (bank.xGrid i)
  have corners (i : bank.X) :
      (xy i).image ExactSites.point = cornerSites (bank.Ix i) (bank.xSites i) B := by
    unfold xy
    rw [ExactSites.corners_spec _ (h.slope_exact i).1 (h.slope_exact i).2, h.x_exact, hBQ]
  let post (k : bank.X × Fin n) (R : State) (f : Hom S R) (z : R.E → 𝓞 K) :=
    R.center.HoldsOn (Cell.hull (cornerSites (bank.Ix k.1) (bank.xSites k.1) B)) z ∧
      (∀ e, WidthLE (z e) (H + 1000 * Real.log B)) ∧
      ∃ D : Cell, R.center.HoldsOn D ((bank.x k.1 k.2 ∘ f) - z) ∧
       ∀ p, bank.M^10 * ‖p‖ ≤ D.support p
  let : Fintype X := Fintype.ofEquiv bank.X i.symm
  have corners' (x : X) : a.nextGrid Bq x = xy (i x) := by
    unfold Sheet.nextGrid xy
    rw [link.left_eq,link.right_eq,link.grid_eq]
  let order := a.keys.pair (DigitLabels.Labels.fin n)
  let runner : X × Fin n → Fan.IntegerPad.Pass ℤ ℤ := fun k : X × Fin n => Fan.shared Bq Mq (a.nextGrid Bq k.1)
  let src (e : S.E) (k : X × Fin n) := chartIntegral K (bank.x (i k.1) k.2 e)
  obtain ⟨T, f, hf, z', hsplit', prog⟩ := Fan.IntegerPad.Pass.ordered_ok (S:=S) order runner src
    (chartIntegral K) (map_zero _) (fun _ => 1/B^160)
    (fun k => post (i k.1,k.2)) fun k R g => by
    obtain ⟨P,fit,record,key⟩ := sp hl0 h4 (bank.x (i k.1) k.2 ∘ g) (fun _ => hx _ _ _)
    exact Fan.one_cut (x:=bank.x (i k.1) k.2 ∘ g) hB hM (bank.xSites (i k.1)) rfl
      ((congrArg (Finset.image ExactSites.point) (corners' k.1)).trans (corners _))
      hMQ P record key hBQ (h.x_wall (i k.1)) fit ((h.holds_x (i k.1) k.2).pull g.map)
  specialize hsplit' T (.id T)
  let z (e : T.E) (k : bank.X × Fin n) := z' e (i.symm k.1,k.2)
  have hsplit (k : bank.X × Fin n) : post k T f (fun e => z e k) := by
    have hs := hsplit' (i.symm k.1,k.2)
    dsimp only at hs
    rw [i.apply_symm_apply] at hs
    exact hs
  obtain ⟨v,showv,proj,val⟩ := prog d u (fun e k => a.x k.1 k.2 e) view
    (fun e => funext fun k => link.x_eq k.1 k.2 e)
  refine ⟨T, f, hf.mono ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [Fintype.card_congr i,mul_comm _ (n : ℝ), mul_assoc]
  have hr : (bank.pull f).SeenRaw q m (C + 2) T.view (fun i ↦ o i ∘ f) :=
    (h.mono hm hl (Nat.le_add_right ..)).pull f.map
  let S' : SeedBank K n T.E :=
    { bank.pull f with
      x i j e := z e (i,j)
      xSites i := cornerSites (bank.Ix i) (bank.xSites i) B
      xGrid := xy }
  refine ⟨S', rfl, ?_, v,i,j,showv,proj,?_⟩
  case refine_2 =>
    refine ⟨link.key_eq,?_,?_,?_,?_,corners',link.left_eq,link.right_eq,
      link.yLo_eq,link.yHi_eq,link.wLo_eq,link.wHi_eq⟩
    · intro x l e
      change (a.splitAll Bq Mq d).value (v e) (x,l) = chartIntegral K (z e (i x,l))
      have hval := congrFun (val e) (x,l)
      simp only [z,Equiv.symm_apply_apply]
      exact hval
    · intro w l e
      change a.y w l ((a.splitAll Bq Mq d).old (v e)) = _
      rw [show (a.splitAll Bq Mq d).old (v e) = u (f e) from proj e]
      exact link.y_eq w l (f e)
    · intro w l e
      change a.w w l ((a.splitAll Bq Mq d).old (v e)) = _
      rw [show (a.splitAll Bq Mq d).old (v e) = u (f e) from proj e]
      exact link.w_eq w l (f e)
    · intro w e
      change a.perm w ((a.splitAll Bq Mq d).old (v e)) = _
      rw [show (a.splitAll Bq Mq d).old (v e) = u (f e) from proj e]
      exact link.perm_eq w (f e)
  refine { hr with
    x_exact := corners
    width_x i j e := ((hsplit (i,j)).2.1 e).mono hc
    holds_x i j := (hsplit (i,j)).1
    x_wall i p hp := by
      change _ ≤ (Cell.hull (cornerSites _ _ _)).support p
      rw [hull_corner]
      exact (mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans (patch_wall h1 _ hp)
    agree := ?_ }
  have extra : ∀ᶠ L : RowSet T.E (𝓞 K) in rowLists T.view (𝓞 K), ∀ i : bank.W, ∀ j : Fin n,
      Listed L ((bank.pull f).Uy i) ((bank.pull f).y i j) ∧
      ∃ D : Cell, T.center.HoldsOn D (((bank.pull f).x (bank.key i) j) - fun e => z e (bank.key i,j)) ∧
        (∀ p, bank.M^10 * ‖p‖ ≤ D.support p) ∧
        Listed L D (((bank.pull f).x (bank.key i) j) - fun e => z e (bank.key i,j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨D,hd,wd⟩ := (hsplit (bank.key i,j)).2.2
    filter_upwards [listCell ((bank.pull f).Uy i) ((bank.pull f).y i j) (hr.holds_y i j),
      listCell D (((bank.pull f).x (bank.key i) j) - fun e => z e (bank.key i,j)) hd] with L a b
    exact ⟨a,D,hd,wd,b⟩
  filter_upwards [hr.agree,extra] with L ok ex
  intro i j
  obtain ⟨vl,_,_,wd,hl⟩ := ex i j
  exact FiniteCuts.adjust (hr.sectors i) hq hr.M_lower vl (hr.y_wall i) (ok i j) hl wd

end SeedBank
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
