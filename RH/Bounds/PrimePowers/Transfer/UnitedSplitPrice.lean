module
public import RH.Bounds.PrimePowers.Balance.UnitedJointScore
public import RH.Bounds.PrimePowers.Transfer.UnitedSplitGrid

/-! All sensor prices are changed on one fixed list of rows and taps.
For the old sensors we keep the given intercepts. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain Primes NumberField
open scoped Classical
namespace RampGeo.Split
variable {N : ℕ} {P d u : ℝ} {A : Grid N d u} {t : Tent}

def Plan.prices (a : Plan t A P) (θ : a.Offset) :
    Prices (a.atPrice a.zero) :=
  let T := a.atPrice θ
  ⟨fun i => (T.head i).b,T.row.b,fun i => (T.side i).b,T.head_neg,T.head_lt,T.side_lt⟩

variable {L I : Type} [Fintype I] {M : ℝ}
   (S : Sensors (𝓞 ℚ) L) {T : Sensors (𝓞 ℚ) L} {lo hi : T.I → ℝ}
   {B : ∀ j, Grid N (lo j) (hi j)} (plans : ∀ j, Plan (T.tent j) (B j) P)

abbrev Values := ∀ j, (plans j).Offset

def start : Values plans := fun j => (plans j).zero

def group (θ : Values plans) : Sensors (𝓞 ℚ) L :=
  {T with tent := fun j => (plans j).atPrice (θ j)}

def offer (θ : Values plans) : ListOf (S ++ group plans (start plans)) :=
  Sum.rec (fun j => Prices.fixed (S.tent j)) (fun j => (plans j).prices (θ j))

lemma priced_eq (θ : Values plans) :
    repriced (S ++ group plans (start plans)) (offer S plans θ) = S ++ group plans θ := by
  have eq : (fun j => (offer S plans θ j).tent) = (S ++ group plans θ).tent := by
    funext j
    cases j <;> rfl
  unfold repriced
  rw [eq]
  rfl

lemma dummy_eq (θ : Values plans) (z : ℝ) :
    (repriced (S ++ group plans (start plans)) (offer S plans θ)).dummy z =
      S.dummy z + T.dummy z := by
  rw [priced_eq,Bose.Paper.dummy_append]
  apply congrArg (S.dummy z + ·)
  unfold Sensors.dummy
  refine Finset.sum_congr rfl ?_
  intro j _
  exact (plans j).dummy _ _

lemma balance (θ : I → Values plans) (φ : Values plans)
    (count : (Fintype.card I : ℝ) = M)
    (mean : ∀ j k, (∑ p, (θ p j).val k) = M * (φ j).val k) :
    Average (S ++ group plans (start plans)) (fun p => offer S plans (θ p))
      (offer S plans φ) M := by
  rintro (j | j)
  · change (∑ _ : I, (S.tent j).row.b) = M * (S.tent j).row.b ∧
      (∀ i, (∑ _ : I, ((S.tent j).head i).b) = M * ((S.tent j).head i).b) ∧
      ∀ i, (∑ _ : I, ((S.tent j).side i).b) = M * ((S.tent j).side i).b
    simp [count]
  · have eq (k : Index N) (a b : ℝ) :
        (∑ p, (a + (b + (θ p j).val k))) =
          M * (a + (b + (φ j).val k)) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,count]
      linarith only [mean j k]
    let a := plans j
    let v := (B j).mesh.grid a.η
    let q (k : v.I) (e : ℝ) := eq k e (v.intercept k)
    refine ⟨q a.c (T.tent j).row.b,?_,?_⟩
    · rintro ⟨i,k⟩
      exact q k ((T.tent j).head i).b
    · intro i
      exact q a.c ((T.tent j).side i).b

end RampGeo.Split
end
