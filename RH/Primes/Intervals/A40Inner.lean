import RH.Primes.Intervals.A40Cuts
import RH.Primes.Intervals.A40Root
import RH.Bounds.PrimePowers.High.Schedule

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
open Finset Real

abbrev Approx (D : Table) (A H : Band) (δ : ℝ) : Prop :=
  Prints D A ∧ A.carrier ⊆ H.carrier ∧ H.logLength - δ ≤ A.logLength

def ratio (D : Table) : ℚ := ∏ i ∈ D, (i.2/i.1)

lemma ratio_log {D : Table} {A : Band} (h : Prints D A) :
    0 < ratio D ∧ log (ratio D) = A.logLength := by
  have mem (i) (hi : i ∈ D) : liftPair i ∈ A.intervals :=
    h.symm ▸ mem_image_of_mem _ hi
  have hp (i) (hi : i ∈ D) : (0:ℝ) < i.1 := A.pos _ (mem i hi)
  have hp' (i) (hi : i ∈ D) : (0:ℝ) < i.2 := (hp i hi).trans (A.lt _ (mem i hi))
  have inj : Function.Injective liftPair := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simpa [liftPair] using he
  constructor
  · exact prod_pos fun i hi => div_pos (Rat.cast_pos.mp (hp' i hi)) (Rat.cast_pos.mp (hp i hi))
  rw [ratio, Rat.cast_prod,log_prod, Band.logLength,h,sum_image inj.injOn]
  · refine sum_congr rfl fun i hi => ?_
    rw [Rat.cast_div, log_div (hp' i hi).ne' (hp i hi).ne']
    rfl
  intro i hi
  rw [Rat.cast_div]
  exact (div_pos (hp' i hi) (hp i hi)).ne'

open Activation.High

/-- Use one degree for the whole preceding stage. The error in each
logarithmic interval length is at most 1/M. -/
def inside (a : History.Roots) (u : ℚ) : Table :=
  a.keys.image (fun y => innerPair y a.k u (8*(a.keys.card+1)))

theorem inner {r : Radius} {H : Band} {a : History.Roots} (ok : a.positive)
    (h : H.intervals = a.centers.image (halfPair r))
    {u : ℚ} (hu : (u:ℝ) = r.inner/2) :
    ∃ A : Band, Approx (inside a u) A H (1/4) := by
  let M := 8*(a.keys.card+1)
  have hM : 0 < M := by unfold M; positivity
  have hp : 0 < u := Rat.cast_pos.mp (show (0:ℝ)<u by rw [hu]; exact half_pos r.inner_pos)
  have hb : (u:ℝ) ≤ 1/2 := by linarith [r.inner_small]
  let f := halfPair r ∘ History.center a.k
  let t (y) := innerPair y a.k u M
  let g := liftPair ∘ t
  have showH : H.intervals = a.keys.image f := by
    rw [h, History.Roots.centers, image_image]
  have mem (y) (hy : y ∈ a.keys) : f y ∈ H.intervals :=
    showH.symm ▸ mem_image_of_mem _ hy
  have exact_y (y) (hy : y ∈ a.keys) : exp (History.center a.k y) ^ a.k = y :=
    History.center_pow ok.1 (ok.2 y (List.mem_toFinset.mp hy))
  have fi : Set.InjOn f a.keys := by
    intro x hx y hy e
    have hc : History.center a.k x = History.center a.k y :=
      sub_left_inj.mp (exp_injective (congrArg Prod.fst e))
    have eq := exact_y x hx
    rw [hc,exact_y y hy] at eq
    exact Rat.cast_injective eq.symm
  have line (y) (hy : y ∈ a.keys) :
      (f y).1 ≤ (g y).1 ∧ (g y).1 < (g y).2 ∧ (g y).2 ≤ (f y).2 ∧
      log (f y).2 - log (f y).1 ≤ log (g y).2 - log (g y).1 + 1/M := by
    obtain ⟨lo,lt,hi,len⟩ := innerPair_spec (exact_y _ hy) ok.1 hp hb hM
    simp only [f,g,Function.comp_apply,halfPair,← hu,log_exp]
    refine ⟨lo,lt,hi,?_⟩
    change _ ≤ log ((t y).2:ℝ) - log ((t y).1:ℝ) + 1/M
    unfold t
    linarith only [len]
  have sep (i) (hi : i ∈ a.keys) (j) (hj : j ∈ a.keys) (ne : i ≠ j) :
      (g i).2 ≤ (g j).1 ∨ (g j).2 ≤ (g i).1 := by
    rcases H.separated _ (mem i hi) _ (mem j hj) (fun e => ne (fi hi hj e)) with h|h
    · exact .inl (((line i hi).2.2.1.trans h).trans (line j hj).1)
    · exact .inr (((line j hj).2.2.1.trans h).trans (line i hi).1)
  have gi : Set.InjOn g a.keys := by
    intro i hi j hj e
    by_contra ne
    have sp := sep i hi j hj ne
    rw [e] at sp
    exact (line j hj).2.1.not_ge (sp.elim id id)
  let A : Band := {
    intervals := a.keys.image g
    pos := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (H.pos _ (mem j hj)).trans_le (line j hj).1
    lt := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (line j hj).2.1
    separated := by
      intro x hx y hy hneq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact sep i hi j hj (fun e => hneq (congrArg g e)) }
  refine ⟨A,?_,?_,?_⟩
  · unfold Prints inside
    rw [image_image]
  · intro x hx
    obtain ⟨i,hi,hx⟩ := A.mem_carrier.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact H.interval_subset (mem j hj) ⟨(line j hj).1.trans hx.1,hx.2.trans (line j hj).2.2.1⟩
  · have hs : (a.keys.card:ℝ)*(1/(M:ℝ)) ≤ 1/4 := by
      unfold M
      push_cast
      field_simp
      linarith
    have hsum : (∑ i ∈ a.keys, (log (f i).2 - log (f i).1)) ≤
        ∑ i ∈ a.keys, (log (g i).2 - log (g i).1 + 1/M) :=
      sum_le_sum fun i hi => (line i hi).2.2.2
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
    rw [Band.logLength,Band.logLength,showH,sum_image fi]
    dsimp only [A]
    rw [sum_image gi]
    linarith only [hs,hsum]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
