module
public import Supplement.Matrix.MatrixBlocks
public import Supplement.Matrix.WeightedCount
public import RH.Coefficients.Family.SectorFamilyFee
public import RH.Finite.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sum over occupied fibres is precisely the N-th power of the
single-letter weight. The finite upper and lower errors are kept separate. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Real Finset Function
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable [Fintype I]

def total (e : I → ℕ) (N : ℕ) (w : Fin N → I) : ℕ := ∑ i, e (w i)

def formula (e : I → ℕ) (c d : ℝ) : ℝ :=
  d * log (∑ i, exp (-(c * e i) / d))

theorem weights (e : I → ℕ) (c d : ℝ) (N : ℕ) :
    (∑ t ∈ groups (total e N), (Nat.card (Fibre (total e N) t) : ℝ) *
      exp (-(c * t) / d)) = (∑ i, exp (-(c * e i) / d))^N := by
  have h := WeightedCount.all_words N (total e N) (groups (total e N))
    (fun i => c * e i) (fun t => c * t)
    (fun i => mem_image_of_mem _ (mem_univ i))
    (fun i => by simp [total,Finset.mul_sum]) d
  simpa only [Fibre,Nat.card_eq_fintype_card,Fintype.card_subtype] using h

theorem num_groups (e : I → ℕ) (N : ℕ) {R : ℕ} (hR : ∀ i, e i ≤ R) :
    (groups (total e N)).card ≤ N*R+1 := by
  suffices groups (total e N) ⊆ range (N*R+1) from
    (card_le_card this).trans_eq (card_range _)
  intro t ht
  obtain ⟨w,_,rfl⟩ := mem_image.mp ht
  refine mem_range.mpr (Nat.lt_succ_of_le ?_)
  simpa [total] using sum_le_card_nsmul univ (fun i => e (w i)) R (fun i _ => hR _)

theorem bounds [Nonempty I] (e : I → ℕ) (c : ℝ) {d : ℝ} (hd : 0 < d) (N : ℕ) :
    (∀ t ∈ groups (total e N), d * log (Nat.card (Fibre (total e N) t)) - c*t ≤
      N * formula e c d) ∧
    ∃ t ∈ groups (total e N), N * formula e c d - d * log (groups (total e N)).card ≤
      d * log (Nat.card (Fibre (total e N) t)) - c*t := by
  let k := total e N
  have hn : (groups k).Nonempty := univ_nonempty.image _
  have live (t : ℕ) (ht : t ∈ groups k) : (0:ℝ) < Nat.card (Fibre k t) := by
    have := occupied ht
    exact_mod_cast Nat.card_pos (α:=Fibre k t)
  have b := WeightedCount.weighted_groups _ hn (fun t => Nat.card (Fibre k t))
    (fun t => c*t) live hd
  have eq : d * log (∑ t ∈ groups k, (Nat.card (Fibre k t) : ℝ) *
      exp (-(c * t) / d)) = N * formula e c d := by
    rw [weights,log_pow,formula]
    ring
  rw [eq] at b
  obtain ⟨up,t,ht,low⟩ := b
  exact ⟨up,t,ht,sub_le_iff_le_add.mpr low⟩

theorem power_bound [Nonempty I] (a b : Plane) (s : I → K) (e : I → ℕ)
    (hs : ∀ i, s i ≠ 0) {c : ℝ} (rate : ∀ i, log (v (s i)) = -(c * (e i:ℝ)))
    (cal : r.Calibrated) (hd : 0 < dist a b) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let P := r.real (Layout.wire a b I) (diag s)
    let m := (groups (total e N)).card
    ∀ᶠ u in G,
      N * formula e c (dist a b) - dist a b * log m - δ ≤ N * P u ∧
      N * P u ≤ N * formula e c (dist a b) + δ + Ground.tax r.width (pair a b) m := by
  have ne (w : Fin N → I) : tpow s N w ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hs (w i)
  have k (w : Fin N → I) : log (v (tpow s N w)) = -(c * total e N w) := by
    rw [tpow_apply,map_prod,Real.log_prod (fun i _ => v.ne_zero (hs _))]
    simp only [total,Nat.cast_sum,rate,Finset.mul_sum,Finset.sum_neg_distrib]
  obtain ⟨up,lo⟩ := bounds e c hd N
  filter_upwards [compare r a b _ _ ne k cal hδ up lo,word_price r a b s hs N] with u test eq
  rwa [eq,WithBot.coe_le_coe,WithBot.coe_le_coe] at test

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
end
