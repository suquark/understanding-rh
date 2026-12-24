module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Weights.FireRegular
public import RH.Geometry.Sharing.Lanes.PaperDyadic
public import RH.Coefficients.Masks.ProofExtrusion
public import RH.Coefficients.Bose.TapPL
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
open Bose Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
  {R L X Y I J : Type} [CommRing R]

namespace Cook
variable (S : Cook R K G v₀)

section
variable [Fintype Y] [Finite I]
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

private def E (d : Pair) : Panel G :=
  S.cost r (extrude a d) (Sum.elim A A)

variable (rule : S.WireRule)

private def H (Y : Type) [Fintype Y] (d : Pair) : Panel G :=
  Fintype.card Y • rule.quote d

private lemma H_wires {d : Pair} (hd : d.b < 0) :
    S.H rule Y d =
      S.cost r (fun p : Σ _ : Y, Unit => r p.1 + d) (fun p => coord p.1) := by
  rw [S.diagonal r (fun y (_ : Unit) => r y + d)]
  simp_rw [rule.wire _ _ hd]
  simp [H]

private lemma H_double (d : Pair) (hd : d.b < 0) :
    S.H rule Y (d + d) = S.H rule Y d + S.H rule Y d := by
  rw [H,H,rule.double d hd,nsmul_add]

private lemma E_zero : S.E r a A 0 = S.cost r a A := by
  apply le_antisymm
  · apply S.cost_mono_reindex
    rintro (i | i)
    · exact ⟨i, rfl, rfl⟩
    · exact ⟨i, (add_zero _).symm, rfl⟩
  · exact S.cost_mono_reindex fun i => ⟨.inl i, rfl, rfl⟩

-- Lower bound by keeping the shifted coordinate taps.
private lemma H_le (h : Full r a A) {d : Pair} (hd : d.b < 0) :
    S.H rule Y d ≤ S.E r a A d := by
  rw [S.H_wires r rule hd]
  refine S.cost_mono_reindex fun p => ?_
  obtain ⟨i, hi, hi'⟩ := h p.1
  exact ⟨.inr i, congrArg (· + d) hi, hi'⟩

private lemma halved {V : Type} [AddCommGroup V] [Module ℝ V] {x y z : V}
    (h : y + z = x + x) :
    (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
  rw [← smul_add, h, smul_add, ← add_smul]
  norm_num

attribute [local implicit_reducible] model
private lemma E_midpoint (d : Pair)
    (r₁ r₂ : Y → Pair) (a₁ a₂ : I → Pair) (d₁ d₂ : Pair)
    (hr : r₁ + r₂ = r + r) (ha : a₁ + a₂ = a + a) (hd : d₁ + d₂ = d + d) :
    S.E r a A d + S.E r a A d ≤ S.E r₁ a₁ A d₁ + S.E r₂ a₂ A d₂ := by
  have he : extrude a₁ d₁ + extrude a₂ d₂ = extrude a d + extrude a d := by
    funext i
    cases i with
    | inl i => exact congrFun ha i
    | inr i =>
      have h : a₁ i + a₂ i = a i + a i := congrFun ha i
      simp only [extrude, Pi.add_apply, Sum.elim_inr]
      rw [add_add_add_comm, h, hd, add_add_add_comm]
  have u := fire_mid S.P S.j S.hnv S.t (model r₁ (extrude a₁ d₁) (Sum.elim A A))
    r₁ r₂ (extrude a₁ d₁) (extrude a₂ d₂)
  dsimp only at u
  rw [halved hr,halved he] at u
  exact u

private lemma cost_translate (d : Pair) :
    S.cost (fun y => r y + d) (fun i => a i + d) A = S.cost r a A :=
  fire_model_translate S.P S.j S.hnv S.hj S.t _ _ _ _

private lemma E_double (h : Full r a A) (d : Pair) :
    S.E r a A (d + d) + S.cost r a A = S.E r a A d + S.E r a A d := by
  apply le_antisymm
  · -- Add the second layer. Since the first layer is a translated
    -- copy of the complete initial list, the increment is bounded
    -- by the cost of adding the first layer.
    have inc := S.increment (fun y => r y + d) (fun i => a i + d) A
      (fun i => a i + d + d) A (model r (extrude a d) (Sum.elim A A)) Signal.var
      (fun y => by
        obtain ⟨i, hi, hi'⟩ := h y
        rw [← lin_coord y Signal.var]
        exact model_taps_of_mem ⟨.inr i, congrArg (· + d) hi, hi'⟩)
      (fun i => model_taps_of_mem ⟨.inr i, rfl, rfl⟩)
    have e : Sum.elim (fun i => a i + d) (fun i => a i + d + d) =
        fun k => extrude a d k + d := by funext k; cases k <;> rfl
    rw [model_addTaps, e, S.cost_translate, S.cost_translate] at inc
    refine le_trans (add_le_add_left (S.cost_mono_reindex ?_) _) inc
    rintro (i | i)
    · exact ⟨.inl (.inl i), rfl, rfl⟩
    · exact ⟨.inr i, add_assoc _ _ _, rfl⟩
  · rw [← S.E_zero r a A]
    exact S.E_midpoint r a A d r r a a (d + d) 0 rfl rfl (add_zero _)

-- Create all translated coordinates at once, then insert one copy of
-- the base model on each set of coordinates. Translation preserves cost.
private lemma two_copies {d : Pair} (hd : d.b < 0) :
    S.E r a A d ≤ S.H rule Y d + S.cost r a A + S.cost r a A := by
  rw [S.H_wires r rule hd]
  let c := fun p : Σ _ : Y, Unit => r p.1 + d
  let C := fun p : Σ _ : Y, Unit => coord (R := R) p.1
  let T := model r (Sum.elim c a) (Sum.elim C A)
  have hw (y : Y) : T.Taps (Signal.var y) (r y + d) := by
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨.inl ⟨y,()⟩, rfl, rfl⟩
  have h := S.increment (fun y => r y + d) Empty.elim Empty.elim
    (fun i => a i + d) A T Signal.var hw isEmptyElim
  unfold T at h
  rw [S.cost_empty, add_zero, model_addTaps] at h
  refine (S.cost_mono_reindex ?_).trans (h.trans (add_le_add (S.cost_join r c C a A) ?_))
  · rintro (i|i)
    · exact ⟨.inl (.inr i), rfl, rfl⟩
    · exact ⟨.inr i, rfl, rfl⟩
  · rw [← S.cost_translate r a A d]
    apply S.cost_mono_reindex
    rintro (i|i)
    · exact i.elim
    · exact ⟨i,rfl,rfl⟩

/-- Compare E(d) and M + H(d) before evaluating either model.
Both double by the same recurrence, and differ by at most the bounded M. -/
lemma cost_extrude_by (hreg : Regular r a A) (h : Full r a A)
    {d : Pair} (hd : d.b < 0) :
    S.cost r (extrude a d) (Sum.elim A A) =
      S.cost r a A + Fintype.card Y • rule.quote d := by
  let D := {x : Pair // x.b < 0}
  let double (x : D) : D := ⟨x.val + x.val, add_neg x.prop x.prop⟩
  let M := S.cost r a A
  let F (x : D) := S.E r a A x.val
  let B (x : D) := M + S.H rule Y x.val
  have hs : Bounded M := S.cost_finite_by rule.bound hreg
  have hF (x : D) : F (double x) + M = F x + F x := S.E_double r a A h _
  have hB (x : D) : B (double x) + M = B x + B x := by
    change M + S.H rule Y (x.val + x.val) + M = _
    rw [H_double S rule x.val x.prop]
    unfold B
    abel
  refine le_antisymm (dyadic_le F B hs double hF hB ?_ ⟨d,hd⟩)
    (dyadic_le B F hs double hB hF ?_ ⟨d,hd⟩)
  · intro x
    unfold B
    rw [add_comm M]
    exact S.two_copies r a A rule x.prop
  intro x
  unfold B
  rw [add_comm _ M]
  exact add_le_add_right (S.H_le r a A rule h x.prop) _

end

section
variable [Fintype Y] [Finite I] [Finite J] {r : Y → Pair}
 {a : I → Pair} {A : I → Y → R} {b : J → Pair} {B : J → Y → R}

/-- A comparison can use a different copy of the same form at each point. -/
lemma cost_cover (cover : ∀ i p, ∃ j, B j = A i ∧ a i p ≤ b j p) :
    S.cost r a A ≤ S.cost r b B := by
  apply S.cost_mono
  intro i
  let D := {j // B j = A i}
  obtain ⟨j,hj,_⟩ := cover i 0
  let : Nonempty D := ⟨⟨j,hj⟩⟩
  have h : (model r b B).Tapped (Signal.lin (A i) Signal.var)
      (finSup (fun k : D => (b k).pl)) :=
    Tapped.finSup fun k => (model_taps_of_mem ⟨k.val,rfl,k.prop⟩).tapped
  refine h.2 _ fun p => ?_
  obtain ⟨k,u,e⟩ := cover i p
  exact e.trans (le_finSup (fun k : D => (b k).pl) ⟨k,u⟩ p)

/-- The sum of the readings of a finite list, kept inside the same panel. -/
def amounts (rule : S.WireRule) (l : List Pair) := (l.map rule.quote).sum

variable (rule : S.WireRule)

lemma amounts_cons (d : Pair) (l : List Pair) :
    S.amounts rule (d::l) = S.amounts rule l + rule.quote d := by
  simp [amounts,add_comm]

@[simp] lemma amounts_nil : S.amounts rule [] = 0 := by simp [amounts]

lemma compare_hinges_by (ha : Regular r a A) (fa : Full r a A)
    (hb : Regular r b B) (fb : Full r b B)
    {l m : List Pair} (hl : ∀ d ∈ l, d.b < 0) (hm : ∀ d ∈ m, d.b < 0)
    (H : ∀ i p, ∃ j, B j = A i ∧ a i p + hinges l p ≤ b j p + hinges m p) :
    S.cost r a A + Fintype.card Y • S.amounts rule l ≤
      S.cost r b B + Fintype.card Y • S.amounts rule m := by
  induction l generalizing I with
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    rw [amounts_cons, nsmul_add, add_comm (_ • _), ←add_assoc,
      ←S.cost_extrude_by r a A rule ha fa hl.1]
    apply ih (ha.duplicate hl.1) (fa.duplicate d) hl.2
    rintro (i|i) p <;> obtain ⟨j,u,e⟩ := H i p <;> refine ⟨j,u,le_trans ?_ e⟩ <;>
      rw [hinges_cons, PL.add_apply]
    · exact add_le_add_right (le_add_of_nonneg_left (posPart_nonneg _)) _
    · change (a i + d) p + _ ≤ _
      rw [Pair.add_apply, add_assoc]
      exact add_le_add_right (add_le_add_left (le_posPart _) _) _
  | nil =>
    induction m generalizing J with
    | nil =>
      simpa using S.cost_cover (r:=r) (a:=a) (A:=A) (b:=b) (B:=B) (by simpa using H)
    | cons d m ih =>
      rw [List.forall_mem_cons] at hm
      rw [amounts_cons, nsmul_add, add_comm (_ • _), ←add_assoc,
        ←S.cost_extrude_by r b B rule hb fb hm.1]
      apply ih (hb.duplicate hm.1) (fb.duplicate d) hm.2
      intro i p
      obtain ⟨j,u,e⟩ := H i p
      rw [hinges_cons, PL.add_apply] at e
      rcases le_total (d.pl p) 0 with h|h
      · rw [show d.pl⁺ p = 0 from posPart_eq_zero.mpr h, zero_add] at e
        exact ⟨.inl j,u,e⟩
      · rw [show d.pl⁺ p = d p from posPart_eq_self.mpr h, ←add_assoc, ←Pair.add_apply] at e
        exact ⟨.inr j,u,e⟩

end

end Cook
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
