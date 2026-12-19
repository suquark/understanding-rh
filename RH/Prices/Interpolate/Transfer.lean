module
public import RH.Prices.Interpolate.Pairs

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch
open ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace InsertRows
variable {X Ω : Type*} {F : Filter Ω} {p q : Ω → X → ℝ}

def closeAt (F : Filter Ω) (p q : Ω → X → ℝ) :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in F, |q z x - p z x| ≤ ε

lemma closeLine (h : closeAt F p q) (a : Line X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in F, |a.val (q z) - a.val (p z)| ≤ ε := by
  induction a generalizing ε with
  | var i => exact h i ε he
  | fixed x => simpa using (Eventually.of_forall (f:=F) fun _ => he.le)
  | sub a b ha hb =>
    filter_upwards [ha (half_pos he),hb (half_pos he)] with z u v
    simp only [Line.val,abs_le] at *
    constructor <;> linarith only [u.1,u.2,v.1,v.2]
  | mul c a ih =>
    by_cases hc : c = 0
    · simpa [hc] using (Eventually.of_forall (f:=F) fun _ => he.le)
    filter_upwards [ih (div_pos he (abs_pos.mpr hc))] with z eq
    simp only [Line.val,← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left eq (abs_nonneg c)).trans_eq
      (mul_div_cancel₀ _ (abs_pos.mpr hc).ne')

lemma transfer (h : closeAt F p q) {r : Patch.Choice X} (a : Valid F p r) :
    Valid F q r := by
  intro ε he
  have all := (eventually_all_finset (r.biUnion id)).mpr
    (fun b _ => closeLine h b (half_pos he))
  filter_upwards [all,a _ (half_pos he)] with z near old
  obtain ⟨s,hs,ok⟩ := old
  refine ⟨s,hs,fun b hb => ?_⟩
  have step := (abs_le.mp (near b (Finset.mem_biUnion.mpr ⟨s,hs,hb⟩))).2
  linarith only [step,ok b hb]

/-- Every affine alternative valid on the old rows remains valid
after correcting a finite set of new rows. -/
theorem exact_old {Y : Type*} {B : Ω → Y → ℝ} (i : X → Y)
    (h : closeAt F p (fun z x => B z (i x)))
    {r : Patch.Choice X} (a : Valid F p r) :
    ∀ᶠ z in closeRows F B, Accept r (fun x => z.2 (i x)) 0 := by
  apply (settled F B).linear (fun x => .var (i x)) r
  have same : closeAt (closeRows F B) (fun z x => B z.1 (i x))
      (fun z x => z.2 (i x)) := fun x _ he => (close he).mono fun _ v => v (i x)
  apply transfer same
  exact fun _ he => over.eventually (transfer h a _ he)

end InsertRows
