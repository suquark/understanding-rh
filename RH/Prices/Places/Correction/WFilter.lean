module
public import RH.Prices.Places.Correction.WChoice
public import Mathlib.Order.Filter.AtTopBot.Prod
public import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Each request is finite, even when the original family is uncountable.
    The first projection keeps the initial tests, including their order.
    The second projection satisfies exact affine consequences. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open scoped Classical
open Filter
variable {X Ω : Type*}

variable {G : Filter Ω} {A : Ω → X → ℝ}

def closeRows (G : Filter Ω) (A : Ω → X → ℝ) : Filter (Ω × (X → ℝ)) :=
  Filter.bind (atTop : Filter (Request G A × ℕ)) fun b =>
    Filter.bind G fun u => Filter.principal {z | z.1 = u ∧
      (∀ a ∈ b.1, Accept a.val z.2 0) ∧ ∀ i, |z.2 i-A u i| ≤ 1/((b.2:ℝ)+1)}

lemma by_rows {P : Ω × (X → ℝ) → Prop} :
    (∀ᶠ z in closeRows G A, P z) ↔
      ∀ᶠ b : Request G A × ℕ in atTop, ∀ᶠ u in G, ∀ y, (∀ a ∈ b.1, Accept a.val y 0) →
        (∀ i, |y i-A u i| ≤ 1/((b.2:ℝ)+1)) → P (u,y) := by
  simp only [closeRows,eventually_bind,eventually_principal,Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.mono fun _ t => t.mono fun u k y a e => k (u,y) ⟨rfl,a,e⟩
  intro h
  refine h.mono fun _ t => t.mono fun u k z e => ?_
  rcases z with ⟨u',y⟩
  obtain ⟨rfl,a,near⟩ := e
  exact k y a near

lemma over : Tendsto Prod.fst (closeRows G A) G := by
  intro s h
  change ∀ᶠ z in closeRows G A, z.1 ∈ s
  exact by_rows.mpr (Eventually.of_forall fun _ =>
    Eventually.mono (show ∀ᶠ u in G, u ∈ s from h) fun _ ok _ _ _ => ok)

theorem projection_eq (G : Filter Ω) (A : Ω → X → ℝ) :
    Filter.map Prod.fst (closeRows G A) = G := by
  refine le_antisymm over ?_
  intro s h
  obtain ⟨b,hb⟩ := (by_rows.mp (show ∀ᶠ z in closeRows G A, z.1 ∈ s from h)).exists
  change ∀ᶠ u in G, u ∈ s
  filter_upwards [hb,responds b.1 (e:=1/((b.2:ℝ)+1)) (by positivity)] with u h r
  obtain ⟨y,a,g⟩ := r
  exact h y a g

theorem holds {r : Choice X} (ok : Valid G A r) :
    ∀ᶠ z in closeRows G A, Accept r z.2 0 := by
  let a : {r : Choice X // Valid G A r} := ⟨r,ok⟩
  apply by_rows.mpr
  filter_upwards [eventually_ge_atTop (({a},0) : Request G A × ℕ)] with b hb
  exact Eventually.of_forall fun _ _ h _ => h a (hb.1 (Finset.mem_singleton_self a))

lemma close {e : ℝ} (he : 0 < e) :
    ∀ᶠ z in closeRows G A, ∀ i, |z.2 i-A z.1 i| ≤ e := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/e)
  apply by_rows.mpr
  filter_upwards [eventually_ge_atTop ((∅,m) : Request G A × ℕ)] with b hb
  have le : 1/((b.2:ℝ)+1) ≤ e := by
    have g : (m:ℝ) ≤ b.2 := Nat.cast_le.mpr hb.2
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ he).mp hm,mul_le_mul_of_nonneg_left g he.le,he]
  exact Eventually.of_forall fun _ _ _ p i => (p i).trans le

def Settled (G : Filter Ω) (A : Ω → X → ℝ) :=
  ∀ r, Valid G A r → ∀ᶠ u in G, Accept r (A u) 0

theorem settled (G : Filter Ω) (A : Ω → X → ℝ) :
    Settled (closeRows G A) Prod.snd := by
  intro r ok
  apply holds
  intro δ hd
  let t := r.biUnion id
  let D := 1 + ∑ f ∈ t, f.size
  have hp : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => Line.size_nn _)
  have k := ok _ (half_pos hd)
  rw [← projection_eq G A,eventually_map]
  filter_upwards [k,close (div_pos (half_pos hd) hp)] with z hz eq
  obtain ⟨s,hs,h⟩ := hz
  refine ⟨s,hs,fun f hf => ?_⟩
  have m : f ∈ t := Finset.mem_biUnion.mpr ⟨s,hs,hf⟩
  have a : f.size ≤ D :=
    (Finset.single_le_sum (f:=Line.size) (fun _ _ => Line.size_nn _) m).trans
      (le_add_of_nonneg_left zero_le_one)
  have e := (f.limited eq).trans ((mul_le_mul_of_nonneg_right a
    (div_pos (half_pos hd) hp).le).trans_eq (mul_div_cancel₀ (δ/2) hp.ne'))
  linarith only [h f hf,(abs_le.mp e).1]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
