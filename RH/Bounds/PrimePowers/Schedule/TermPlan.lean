module
public import RH.Bounds.PrimePowers.Transfer.UnitedSplitLoads

/-! For each sensor, allocate the local charges and form the uniformly
raised comparison on its own grid.  The same prime set is used by all. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain Primes NumberField
open scoped Classical
namespace RampGeo.Split
variable {L : Type} {T : Sensors (𝓞 ℚ) L} {N : ℕ} {P M g u : ℝ}
    {lo hi : T.I → ℝ} {B : ∀ j, Grid N (lo j) (hi j)}

theorem prepare_group (plans : ∀ j, Plan (T.tent j) (B j) P)
    (window : ∀ j, (T.tent j).Window (lo j) (hi j) P)
    (simple : ∀ j, IsEmpty (T.tent j).J)
    (d : T.I → ℝ) (crest : ∀ j, 0 < d j ∧ (T.tent j).f (d j) ≤ (T.tent j).g (d j))
    (D : Finset Nat.Primes) (cert : ∀ j, (B j).Certified D g)
    (hm : M = D.card) (one : 1 ≤ M) (hg : 0 < g) (hu : 0 < u) (hp : 0 < P)
    (small : ∀ j, u*M*g ≤ (plans j).r/2) :
    ∃ θ : D → Values plans, ∃ φ : Values plans,
      let hot := group plans φ
      let base := group plans (start plans)
      (∀ j k, (φ j).val k = u*g) ∧
      (∀ j k, ∑ p, (θ p j).val k = M*(φ j).val k) ∧
      (∀ j (p : D), RampTags.Covered p.val (u*M) ((group plans (θ p)).tent j)
        (base.tent j) ((B j).ticket (T.tent j) p.val)) ∧
      (∀ j, 0 < d j ∧ (hot.tent j).f (d j) ≤ (hot.tent j).g (d j)) ∧
      (∀ j x, x ≤ d j → (hot.tent j).g x = (hot.tent j).row x) ∧
      (∀ j x, (hot.tent j).W x ≤ u*g + P) ∧ hot.lower (fun _ => u*g) = base := by
  subst M
  choose charges total covered using fun j => (plans j).choose_prices (window j)
    hg (mul_pos hu (zero_lt_one.trans_le one)) (cert j) (small j)
  let θ (p : D) : Values plans := fun j => charges j p
  let φ : Values plans := fun j => ⟨fun _ => u*g,fun _ => ⟨(mul_pos hu hg).le,
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hu.le one) hg.le).trans ((small j).trans (half_le_self (plans j).pos.le))⟩⟩
  let hot := group plans φ
  let base := group plans (start plans)
  have line (j : T.I) : (hot.tent j).lower (u*g) = base.tent j :=
    (plans j).uniform_exact (φ j) (c:=u*g) (fun _ => rfl)
  refine ⟨θ,φ,fun _ _ => rfl,?_,fun j p => covered j p,?_,?_,?_,?_⟩
  · exact fun j k => (total j k).trans (show u*D.card*g = D.card*(u*g) by ring)
  · exact fun j => ⟨(crest j).1,(plans j).rise (φ j) (crest j).2⟩
  · exact fun j _ _ => ((plans j).good (φ j).val (φ j).prop).row_before (simple j)
  · intro j x
    have bound : (base.tent j).W x ≤ P := (plans j).bound _ (window j) hp x
    erw [← line j,Tent.W_lower,max_eq_left (mul_pos hu hg).le] at bound
    exact sub_le_iff_le_add'.mp bound
  · unfold Sensors.lower group
    congr 1
    exact funext line

end RampGeo.Split
end
