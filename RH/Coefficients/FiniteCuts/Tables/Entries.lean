module
public import RH.Coefficients.FiniteCuts.Tables.LocalGrid

/-! Translate precisely the finite cell and sensor hypotheses.
The constraints in one computation use the same centre ℓ. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

section
variable {R L X : Type} [CommRing R] {T : Catalogue R L X}
    {i : ℕ} {f : L → R} {A B : LimitSet}

lemma Stable.meet (a : Stable T T.p i f A) (b : Stable T T.p i f B) :
    Stable T T.p i f (fun t => A t ∩ B t) :=
  ((Scene.enter (start T) a).meet (Scene.enter (start T) b)).finish

lemma Stable.family {I : Type} (F : Finset I) (g : I → PL)
    (entry : ∀ j ∈ F, Stable T T.p i f (low (g j))) :
    ∃ A, Stable T T.p i f A ∧
      ∀ t z, z ∈ A t → ∀ j ∈ F, g j z ≤ 3*t/4 := by
  induction F using Finset.induction_on with
  | empty =>
    let w := Pair.pl 0
    have c : Stable T T.p i f (low w) := by
      refine ⟨⟨_,sublevel w.isPL,fun t => ?_⟩,fun r t _ _ => On.can ⟨w,.read (.tap (.center _)),?_⟩⟩
      · simp [low,height,sectionAt]
      · intro z hz
        exact (lt_of_not_ge (show ¬ w z ≤ height t from hz)).le
    exact ⟨_,c,by simp⟩
  | @insert j J _ ih =>
    obtain ⟨A,h,k⟩ := ih (fun i hi => entry i (Finset.mem_insert_of_mem hi))
    refine ⟨_, h.meet (entry j (Finset.mem_insert_self _ _)),?_⟩
    intro t z hz i hi
    rcases Finset.mem_insert.mp hi with rfl|hin
    · exact hz.2
    · exact k t z hz.1 i hin
end

open Activation Activation.LowSensors Primes NumberField Real
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {E : Type} {S : Sensors (𝓞 K) E} {v : FinPlace K} {ρ ℓ : ℝ}
    {rows : RowSet E (𝓞 K)} {m : ℕ}

lemma at_cell {x : E → 𝓞 K} {U : Cell} (h : Listed rows U x) :
    (Planar.job (entries S rows v m) ℓ ρ).atLevel m (v.toWhole ∘ x)
      {z | U.support z ≤ 3/4} := by
  have e (j : Plane) (hj : j ∈ U.vertices) :
      Stable (entries S rows v m) (entries S rows v m).p m (v.toWhole ∘ x)
        (low (Pair.pl ⟨j,0⟩)) :=
    Stable.entry (entries S rows v m) (.inl ⟨(j,x),h _ hj⟩)
  obtain ⟨A,hA,g⟩ := Stable.family U.vertices (fun j => Pair.pl ⟨j,0⟩) e
  refine ⟨A,hA,fun t ht z hz => ?_⟩
  have ht' := (Planar.job (entries S rows v m) ℓ ρ).pos t ht
  simp only [mem_ofPred_eq,U.support_eq,Finset.sup'_le_iff]
  intro u hu
  rw [real_inner_smul_right,inv_mul_le_iff₀ ht']
  have hh := g t z hz u hu
  simp only [Pair.pl_apply,Pair.apply_def,add_zero] at hh
  linarith


lemma at_sensor {a : Low Q E} {C : ℝ} (d : Depth S a ρ C) (hc : 1 ≤ C)
    (hl : 0 < ℓ) :
    (Planar.job (entries S rows v m) ℓ ρ).atLevel 1 (v.toWhole ∘ a.x)
      {z | ¬ (ℓ*z 0 ∈ a.S.carrier ∧ 3/4 < a.v*z 0)} := by
  let q : ℝ := v.resPrime.val
  have hq : 0 < q := by unfold q; exact_mod_cast v.resPrime.property.pos
  let W (j : S.I) := (S.tent j).mask.profile.rescale q
  let F := Finset.univ.filter (fun j : S.I => S.z j = a.x)
  have e (j : S.I) (hj : j ∈ F) :
      Stable (entries S rows v m) (entries S rows v m).p 1 (v.toWhole ∘ a.x)
        (low (W j)) := by
    rw [← (Finset.mem_filter.mp hj).2]
    exact Stable.entry (entries S rows v m) (.inr j)
  obtain ⟨A,hA,g⟩ := Stable.family F W e
  refine ⟨A,hA,fun t ht z hz => ?_⟩
  obtain ⟨ht',close⟩ := (match_strip (ρ:=ρ) (ℓ:=ℓ) (t:=t) hq).mp ht
  rintro ⟨hm,gt⟩
  change ℓ * (t⁻¹*z 0) ∈ a.S.carrier at hm
  change 3/4 < a.v * (t⁻¹*z 0) at gt
  have hx : 0 < t⁻¹*z 0 := pos_of_mul_pos_right (a.S.pos_of_mem hm) hl.le
  have hz0 : 0 < z 0 := pos_of_mul_pos_right hx (inv_pos.mpr ht').le
  have dist : |log (q * z 0) - log (ℓ*(t⁻¹*z 0))| ≤ ρ := by
    rw [log_mul hq.ne' hz0.ne',log_mul hl.ne' hx.ne',
      log_mul (inv_pos.mpr ht').ne' hz0.ne',log_inv]
    rw [log_mul hq.ne' ht'.ne'] at close
    convert close using 2
    ring
  obtain ⟨w,⟨j,hj,hw⟩,deep⟩ := d _ hm _ (mul_pos hq hz0) dist
  have obs := g t z hz j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  simp only [W, PL.rescale_apply, Tent.mask_profile, PiLp.smul_apply,smul_eq_mul,hw] at obs
  have strict : 3*t/4 < a.v*z 0 := by
    rw [mul_left_comm,lt_inv_mul_iff₀ ht'] at gt
    linarith
  have strong := mul_lt_mul_of_pos_left strict hq
  have le := deep.trans (div_le_iff₀ hq |>.mp obs)
  have base := le_mul_of_one_le_left (mul_pos a.v_pos (mul_pos hq hz0)).le hc
  linarith only [base, le, strong]



end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
