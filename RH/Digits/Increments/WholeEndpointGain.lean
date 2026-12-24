import RH.Digits.Increments.WholeEndpoint
import RH.Digits.Increments.WholeEndpointRows
import RH.Digits.Increments.WholeEndpointBase
import RH.Digits.Increments.BinaryAccount

/-! The upper digit stays at its original site. Record the earlier carry
at the target depth and interpolate only the corrected bit. -/

noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Probes
open Filter UniformPrice
open scoped RealInnerProductSpace Classical
namespace UniformDigits.Whole.Endpoint
open BinaryConvex
open BinaryAccount (yRay yRay_apply)

/-- The reflection, the truncation and the price of a complete
vertical read have a combined error of at most 8/B^120. Divide
by γσ = B^(-105) before comparing the remaining terms. -/
private theorem shell {B C D : ℝ} (hB : 16 ≤ B)
    (cost : C + D ≤ c - (1/B^60)*(1/B^45)*(c/2 - 6/B^2) + 3/B^120) :
    C + (1/B^60)*(1/B^45)*(c/2 - 6/B^2 - 8/B^15) + (D+1/B^120) ≤ c - 3*c/B^120 := by
  have hp : 0 < B := by linarith only [hB]
  have hc : 3*c/B^120 ≤ 4/B^120 :=
    div_le_div_of_nonneg_right (by linarith only [c_bounds.2]) (by positivity)
  have eq : (1/B^60)*(1/B^45)*(8/B^15) = 8/B^120 := by ring
  simp only [div_eq_mul_inv] at cost hc eq ⊢
  linarith only [cost,hc,eq]

private theorem room {B : ℕ} (hb : 16 ≤ B) :
    plus B hb < 1 ∧ c/2 + c*plus B hb ≤
      (1-gamma B)*(c/2-6/(B:ℝ)^2-8/(B:ℝ)^15) + 7/(B:ℝ)^2 := by
  have hB := base_ge B hb
  have hp := base_pos B hb
  have ha := gamma_pos B hb
  have tiny : gamma B ≤ 1/(B:ℝ)^15 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (base_one B hb) (by decide : 15 ≤ 60))
  have lim : plus B hb ≤ gamma B * 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [sigma_le B hb]) ha.le
  have fit : 8/(B:ℝ)^15 + 3*gamma B ≤ 1/(B:ℝ)^2 := by
    have spare : 11/(B:ℝ)^15 ≤ 1/(B:ℝ)^2 := by
      field_simp
      linarith only [BinaryProfile.slack hB 0 13 (by decide)]
    linear_combination spare + 3*tiny
  have st : 1/(B:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (base_one B hb))
  refine ⟨by linarith only [lim,fit,st,show 0 < 8/(B:ℝ)^15 by positivity],?_⟩
  have copy := mul_le_of_le_one_left
    (show 0 ≤ plus B hb from mul_nonneg ha.le (add_nonneg zero_le_one (sigma_nonneg B hb)))
    c_bounds.2.le
  have cap := mul_le_of_le_one_right ha.le (show c/2-6/(B:ℝ)^2-8/(B:ℝ)^15 ≤ 1 by
    linarith only [c_bounds.2,show 0 ≤ 6/(B:ℝ)^2 by positivity,show 0 ≤ 8/(B:ℝ)^15 by positivity])
  linear_combination cap + copy + fit + lim


variable {E : Type} [Nonempty E] {n : ℕ} {V : View Plane E}
    {Y : E → Fin n → ZMod 2} {B : ℕ}

/-- The origin is available in the centered view. The other end is the actual
common high site. Only its lower bound is used to price this digit. -/
private theorem endpoints {A : ℝ}
    (high : V.center.Holds (A • !₂[0,1]) Y)
    (height : (B:ℝ)^5000 ≤ A)
    (X : Batch 2 E) (i : Fin n) :
    (paperDepth V X).Has ((paperDepth V X).ι (fun e => Y e i)) (yRay B) := by
  refine ⟨0, Rule.mono (Rule.sup (Rule.holds (high.map (fun x => x i)))
    (Rule.holds ((V.holds_zero Y).map (fun x => x i)))) ?_⟩
  intro P
  have hi : ⟪!₂[0,1], P⟫ = P 1 := by simp [plane_inner]
  rw [yRay_apply, real_inner_smul_left, hi, inner_zero_left]
  rcases le_total (P 1) 0 with h|h
  · exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (le_max_right ..))
      (le_max_right ..)
  exact max_le_max (mul_le_mul_of_nonneg_right height h) le_rfl

variable {Ω : Type*} {G : Filter Ω} {J : Ice G (ZMod 2)}
    [Finite E] {z b : E → Fin n → ZMod 2} {L : Ω → ℝ}

theorem at_one {F : Type} [Finite F] [Nonempty F]
    (P : View Plane F) (g : F → Fin n → ZMod 2) (N : ℕ) {B : ℕ} (hb : 16 ≤ B)
    {A : ℝ} (high : V.center.Holds (A • !₂[0,1]) Y)
    (height : (B:ℝ)^5000 ≤ A)
    (cert : BinaryDepth.Certificates V Y z b
      (xProfile B hb) (clipped N (wave B hb)) (paidDepth B hb) (gamma B) (plus B hb))
    {d : E → Fin n → ZMod 2} (hd : V.center.Holds (xPlus N) d)
    (under : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in G, J.center V a ≤ L a + ε)
    (mirror : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in G, L a + n*(c - 3*c/(B:ℝ)^120) ≤
      J.center (V ⊔ View.copy !₂[0,1] b) a + ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in G, L t + n*c/2 ≤
      J.center (P.prod V ⊔ View.copy axis (fun e => g e.1 + z e.2 - d e.2)) t -
        J.center P t + n/(B:ℝ) + ε := by
  obtain ⟨C,D,start,finish,cost⟩ := BinaryAccount.account B hb
  have hB := base_ge B hb
  have hp := base_pos B hb
  have hγ := gamma_pos B hb
  have hγv : gamma B < plus B hb :=
    lt_mul_of_one_lt_right hγ (lt_add_of_pos_right _ (sigma_pos B hb))
  obtain ⟨hv,space⟩ := room hb
  let r := (plus B hb - gamma B)/(1 - gamma B)
  have hden := sub_pos.mpr (hγv.trans hv)
  have hr : 0 < r := div_pos (sub_pos.mpr hγv) hden
  have hs : r*(1-gamma B) = (1/(B:ℝ)^60)*(1/(B:ℝ)^45) := by
    rw [show r * _ = _ from div_mul_cancel₀ (plus B hb - gamma B) hden.ne']
    change (1/(B:ℝ)^60)*(1+1/(B:ℝ)^45) - 1/(B:ℝ)^60 = _
    ring
  let Q := P ⊔ View.copy (plus B hb • axis) g
  let W := Q.prod V
  let y : F × E → Fin n → ZMod 2 := fun e => g e.1 + z e.2 - d e.2
  have old : V.comap (Prod.snd : F × E → E) ≤ W.center := le_sup_right.trans W.le_center
  have hold : W.center.Holds (plus B hb • axis) (g ∘ Prod.fst) :=
    .actual fun _ _ h => h.1.1.2 rfl
  have hw (p : Plane) := (clipped_le N _ p).trans (wave_bound B hb p)
  have joint := cert_carry cert old hold (hd.pull_center old) hγ.le hγv.le hv.le hw (by
    intro p
    rw [← Cell.support_seg]
    exact min_le_right ..)
  have left : 0 ≤ 1 - r := sub_nonneg.mpr ((div_le_one hden).mpr
    (sub_le_sub_right hv.le _))
  have hδ : 0 < r * ε / 3 := by positivity
  have atzero : xProfile B hb 0 ≤ yRay B 0 :=
    by rw [x_origin,yRay_apply];simp
  have upper := compare_scaled (J:=J) joint hγ hγv hv atzero
    (fun _ h => endpoints (B:=B) ((high.pull_center old).mono (View.center_mono h)) height ∅)
    hw (paid_nonneg B hb)
    (rho_smul B hb) (rho_nonneg B hb) (rho_cap B hb)
    (show 0 < 2*(B:ℝ)^120 by positivity) (shell_cap B hb)
    start finish (show 0 < 1/(B:ℝ)^120 by positivity) hδ
  have held_eq : W = P.prod V ⊔ View.copy (plus B hb • axis) (g ∘ Prod.fst) :=
    View.ext fun _ _ _ => and_right_comm
  have far_eq : W ⊔ View.copy !₂[0,1] (b ∘ Prod.snd) =
      Q.prod (V ⊔ View.copy !₂[0,1] b) := sup_assoc _ _ _
  have base : P ≤ Q := le_sup_left
  have last : (P.prod V ⊔ View.copy axis y) ⊔ View.copy (plus B hb • axis) (g ∘ Prod.fst) =
      W ⊔ View.copy axis y := by rw [held_eq,sup_right_comm]
  filter_upwards [upper, mirror _ hδ, under _ hδ, J.center_prod Q V,
    J.center_prod Q (V ⊔ View.copy !₂[0,1] b), J.center_mono base,
    endpoint J (P.prod V ⊔ View.copy axis y) (g ∘ Prod.fst) (hγ.trans hγv).le]
      with t hU hM hL pre post low carry
  rw [far_eq,post,pre] at hU
  simp only [Function.comp_apply] at hU
  rw [last] at carry
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have read : L t + n*((1-gamma B)*(c/2-6/(B:ℝ)^2-8/(B:ℝ)^15)) ≤
      J.center (W ⊔ View.copy axis y) t - J.center Q t + ε := by
    apply (mul_le_mul_iff_right₀ hr).mp
    unfold r y at *
    linear_combination hU + hM + mul_le_mul_of_nonneg_left hL left +
      mul_nonneg hr.le hδ.le + mul_le_mul_of_nonneg_left (shell hB cost) hn +
      n * (c/2-6/(B:ℝ)^2-8/(B:ℝ)^15) * hs
  unfold y at read carry
  have fit : 7/(B:ℝ)^2 ≤ 1/(B:ℝ) := by field_simp; linarith only [hB]
  linear_combination read + carry + low + mul_le_mul_of_nonneg_left space hn +
    mul_le_mul_of_nonneg_left fit hn

end UniformDigits.Whole.Endpoint
end
