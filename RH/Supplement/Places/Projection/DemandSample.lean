module
public import RH.Supplement.Places.Projection.DemandLayer
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open Filter Real
open scoped Classical
variable {I Ω : Type*} {G : Filter Ω}

namespace Ladder
variable (r : Ladder G I)

def samples : Filter (Ω × ℕ) :=
  Filter.bind (atTop : Filter (Request I)) fun b =>
    Filter.bind G fun u => Filter.principal {z | z.1 = u ∧ r.good b u z.2}

lemma by_sample {P : Ω × ℕ → Prop} :
    (∀ᶠ z in r.samples, P z) ↔
      ∀ᶠ b : Request I in atTop, ∀ᶠ u in G, ∀ n, r.good b u n → P (u,n) := by
  simp only [samples,eventually_bind,eventually_principal,Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.mono fun _ t => t.mono fun u k n a => k (u,n) ⟨rfl,a⟩
  intro h
  refine h.mono fun _ t => t.mono fun u k z e => ?_
  rcases z with ⟨u',n⟩
  obtain ⟨rfl,a⟩ := e
  exact k n a

lemma each {P : Ω × ℕ → Prop} (h : ∀ n, ∀ᶠ u in G, P (u,n)) : ∀ᶠ z in r.samples, P z := by
  apply r.by_sample.mpr
  refine Eventually.of_forall fun b => ?_
  filter_upwards [(eventually_all_finset (Finset.range (r.ceiling b))).mpr
    (fun n _ => h n)] with u all n hn
  exact all n (Finset.mem_range.mpr hn.1)

lemma projection : Filter.map Prod.fst r.samples = G := by
  refine le_antisymm ?_ ?_
  · intro s h
    change ∀ᶠ z in r.samples, z.1 ∈ s
    exact r.each fun _ => h
  intro s h
  obtain ⟨b,hb⟩ := (r.by_sample.mp (show ∀ᶠ z in r.samples, z.1 ∈ s from h)).exists
  change ∀ᶠ u in G, u ∈ s
  filter_upwards [hb,r.meets b] with u h e
  obtain ⟨n,ok⟩ := e
  exact h n ok

def measured (z : Ω × ℕ) (x : I) := r.val z.2 z.1 x

theorem close (x : I) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in r.samples, |r.measured z x - r.val (z.2+1) z.1 x| ≤ δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/δ)
  apply r.by_sample.mpr
  filter_upwards [eventually_ge_atTop (({x},m) : Request I)] with b hb
  have le : 2*fee b ≤ δ := by
    have g : (m:ℝ) ≤ b.2 := Nat.cast_le.mpr hb.2
    rw [fee,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hd).mp hm,mul_le_mul_of_nonneg_left g hd.le,hd]
  exact Eventually.of_forall fun _ _ h => (h.2 x (hb.1 (Finset.mem_singleton_self x))).trans le

theorem under (x : I) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in r.samples, r.measured z x ≤ r.val 0 z.1 x + δ := by
  apply r.each
  intro n
  change ∀ᶠ u in G, r.val n u x ≤ r.val 0 u x + δ
  induction n generalizing δ with
  | zero => exact Eventually.of_forall fun _ => le_add_of_nonneg_right hd.le
  | succ n ih =>
    filter_upwards [r.step n x (half_pos hd),ih (half_pos hd)] with u a b
    linarith only [a,b]

end Ladder
end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
