module
public import RH.Coefficients.Wires.FireGrid
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

lemma OnFace.hot_product {D : Type} [Fintype D] {x y : D → K}
    {f : D → ℝ} (hp : ∀ i, OnFace (f i) (x i) (y i)) :
    OnFace (∑ i, f i) (∏ i, x i) (∏ i, y i) := by
  classical
  generalize (Finset.univ : Finset D) = s
  induction s using Finset.induction_on with
  | empty => constructor <;> simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (hp i).mul ih

section
variable (j₀ : R →+* K) (T : Bose R L X) (w : X → ℝ) (c : T.I → ℝ)
  (z : T.I → Signal R L X)
  (hz : ∀ l i, IsFace w (c i) (plainSeries j₀ l (T.tap i)) (plainSeries j₀ l (z i)))

variable (u v : BoseWeight K L X) (hu : ∀ l, IsFace w 0 (u l) (v l))
include hz hu

/-- Tap faces are respected through to the entries of the graded array. -/
lemma hot_face (l : L) (d : Deg X T.I) :
    OnFace (Finsupp.weight w d.1 - Finsupp.weight c d.2)
      (T.hotEntry j₀ u l d) (({ T with tap := z } : Bose R L X).hotEntry j₀ v l d) := by
  let U := { T with tap := z }
  have hp (e : T.I →₀ ℕ) : IsFace w (Finsupp.weight c e)
      (plainSeries j₀ l (T.powers e)) (plainSeries j₀ l (U.powers e)) := by
    induction e using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, powers_zero, powers_zero, map_one]
      exact .one _
    | add _ _ ie ie' =>
      rw [map_add, powers_add, powers_add, map_mul, map_mul]
      exact ie.mul ie'
    | single i n =>
      rw [Finsupp.weight_single, powers_single, powers_single, map_pow, map_pow]
      exact (hz l i).pow n
  rw [← zero_add (Finsupp.weight c d.2)]
  exact (hu l).mul (hp _) _

end

variable [Finite L] [Finite X] (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K)  (t : ℝ)
lemma fire_face (T : Bose R L X) (w : X → ℝ) (c : T.I → ℝ)
    (z : T.I → Signal R L X)
    (hz : ∀ l i, IsFace w (c i) (plainSeries j₀ l (T.tap i)) (plainSeries j₀ l (z i)))
    (u v : BoseWeight K L X) (hu : ∀ l, IsFace w 0 (u l) (v l)) :
    ({T with tap := z} : Bose R L X).fire P j₀ t v ≤ T.fire P j₀ t u := by
  rw [← hotGrid_fire,← hotGrid_fire,PriceDescent.Window.Family.graded,PriceDescent.Window.Family.graded,Panel.le_rows]
  apply Costs.of_le
  rintro ⟨⟨n,d⟩,hn,hd⟩
  let U := (T.hotGrid j₀ t u)
  let V := ({T with tap := z} : Bose R L X).hotGrid j₀ t v
  let F := (Finsupp.weight w).comp (AddMonoidHom.fst _ (T.I →₀ ℕ)) -
    (Finsupp.weight c).comp (AddMonoidHom.snd (X →₀ ℕ) _)
  have h (x : (Fin n → L) × Word n d) :
      OnFace (F d) (U.sector n d x) (V.sector n d x) := by
    have h := OnFace.hot_product (f := fun i => F (x.2 i))
      (fun i => hot_face j₀ T w c z hz u v hu (x.1 i) (x.2 i))
    rw [← map_sum,x.2.sum_eq] at h
    exact h
  have h0 : F d = 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hd
    exact (h x).weight_zero hx
  have eq : V.sector n d = U.sector n d :=
    funext fun x => (h x).eqn.trans (ite_eq_left h0)
  refine ⟨⟨⟨n,d⟩,hn,eq ▸ (show V.sector n d ≠ 0 from hd)⟩,Eventually.of_forall fun u => ?_⟩
  change P.grade V _ u ≤ P.grade U _ u + 0
  simp only [PriceDescent.Window.Family.grade,eq,add_zero]
  exact le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
