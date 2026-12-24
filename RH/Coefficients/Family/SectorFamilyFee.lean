module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Family.SectorFamilyBlock
import all RH.Coefficients.Sectors.Comparison
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {L X I : Type} [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

open Graded.Transform Envelope
variable (hv : IsNonarchimedean v)
variable {L' Y J : Type} [Finite Y] [Finite J] [Finite L']
  {a : Graded K L X I} {b : Graded K L' Y J}
  {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)

lemma binary_tax {s N k : ℕ} (size : s ^ k ≤ 2 ^ N)
    {c ε : ℝ} (he : 0 < ε) (pay : 2*c ≤ k * ε) :
    (Nat.clog 2 s : ℝ) * c ≤ N * ε := by
  by_cases hs : 1 < s
  · have a : k ≤ N := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      ((Nat.pow_le_pow_left hs k).trans size)
    have b : (Nat.clog 2 s - 1) * k ≤ N := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      rw [Nat.pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_pred_clog_lt_self (by decide) hs).le k).trans size
    have b' : (Nat.clog 2 s) * k ≤ N * 2 := by
      rw [Nat.sub_mul,one_mul] at b
      omega
    have q : (Nat.clog 2 s : ℝ) * k ≤ N * 2 := by exact_mod_cast b'
    linarith only [mul_le_mul_of_nonneg_right q he.le,
      mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg (Nat.clog 2 s))]
  rw [Nat.clog_of_right_le_one (le_of_not_gt hs)]
  simp only [Nat.cast_zero,zero_mul]
  exact mul_nonneg (Nat.cast_nonneg _) he.le

include hv in
theorem pay_block {S : Finset Plane} (hs : S.Nonempty) (x : b.LiveTest)
    {m : ℕ} (hm : 0 < m) (sup : (T.dstView m x.val.1 x.val.2).supp ⊆ S)
    (t : Finset (Deg X I)) (ht : t.Nonempty)
    (eq : T.output m x.val.1 x.val.2 = ∑ d ∈ t, T.piece m x.val.1 x.val.2 d)
    {ε : ℝ}
    (size : Ground.tax r.width S t.card ≤ (m*x.val.1:ℕ) * ε) :
    ∃ l : Finset a.LiveTest, ∀ᶠ u in G, ∃ y ∈ l,
      r.grade b x u ≤ r.grade a y u + η + ε := by
  rcases x with ⟨⟨n,e⟩,hn,hb⟩
  simp only at sup eq size ⊢
  let live := {d : ↥t // a.sector (m*n) d ≠ 0}
  let out : live → a.LiveTest := fun d =>
    ⟨⟨m*n,d.val.val⟩,mul_pos hm hn,d.property⟩
  refine ⟨Finset.univ.image out,?_⟩
  filter_upwards [r.cost_block hv T hs hb sup t ht eq]
    with u ⟨d,hd,nd,bound⟩
  let z : live := ⟨⟨d,hd⟩,nd⟩
  refine ⟨out z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,?_⟩
  simp only [grade,out,z,← sub_le_iff_le_add,le_div_iff₀ (show (0:ℝ) < ((m*n:ℕ):ℝ) by positivity)]
  unfold seen at bound
  push_cast at bound size ⊢
  rw [mul_comm _ (n:ℝ),←mul_assoc,sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [bound,size]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
