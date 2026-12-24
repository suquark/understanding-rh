module
public import RH.Bounds.Demand.FiniteCosts
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max

/-! A comparison at any real shift ratio. A finite union of reply lists
suffices for each improvement. -/
@[expose] public noncomputable section
namespace RampGeo.Split
open Filter OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {Ω α β : Type*} {G : Filter Ω} {Y H D : α → Ω → ℝ} {Z : β → Ω → ℝ}
    {θ c e : ℝ}

theorem endpoints (hθ : 0 < θ) (line : ∀ a u, (1+θ)*Y a u = H a u + θ*D a u)
    (left : Costs G H Z e) (right : Costs G D Z c) :
    Costs G Y Z ((e+θ*c)/(1+θ)) := by
  have pos := add_pos zero_lt_one hθ
  intro a ε he
  obtain ⟨s,hs⟩ := left a ε he
  obtain ⟨t,ht⟩ := right a ε he
  refine ⟨s ∪ t,?_⟩
  filter_upwards [hs,ht] with u ⟨i,hi,li⟩ ⟨j,hj,lj⟩
  obtain ⟨k,hk,best⟩ := Finset.exists_max_image (s ∪ t) (fun k => Z k u)
    ⟨i,Finset.mem_union_left _ hi⟩
  refine ⟨k,hk,?_⟩
  have lh := li.trans (add_le_add_left (add_le_add_left (best i (Finset.mem_union_left _ hi)) _) _)
  have ld := lj.trans (add_le_add_left (add_le_add_left (best j (Finset.mem_union_right _ hj)) _) _)
  rw [←sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff₀' pos]
  linarith only [line a u,lh,mul_le_mul_of_nonneg_left ld hθ.le]

/-- Above the target by ε, one step lowers the current bound by at
least εθ/(1+θ). Hence finitely many steps suffice at each tolerance. -/
theorem merge_prices (hθ : 0 < θ) (line : ∀ a u, (1+θ)*Y a u = H a u + θ*D a u)
    (rough : Costs G Y Z c) (hot : Costs G H Y e) (drop : Costs G D Z 0) :
    Costs G Y Z (e/θ) := by
  have close (ε : ℝ) (he : 0 < ε) : Costs G Y Z (e/θ + ε) := by
    by_contra fail
    let δ := ε*θ/(1+θ)
    have pos := add_pos zero_lt_one hθ
    have pd : 0 < δ := div_pos (mul_pos he hθ) pos
    have step (b : ℝ) (h : Costs G Y Z b) : Costs G Y Z (b-δ) := by
      have gt : e/θ + ε < b := lt_of_not_ge fun le => fail (h.mono le)
      have hi := (div_lt_iff₀' hθ).mp (lt_sub_iff_add_lt.mpr gt)
      have bound := endpoints hθ line (hot.trans h) drop
      rw [mul_zero,add_zero] at bound
      refine bound.mono ?_
      rw [le_sub_iff_add_le]
      unfold δ
      rw [←add_div,div_le_iff₀' pos]
      linarith only [hi]
    have iterate (n : ℕ) : Costs G Y Z (c - n*δ) := by
      induction n with
      | zero => simpa using rough
      | succ n ih =>
        rw [Nat.cast_succ,add_mul,one_mul,←sub_sub]
        exact step _ ih
    obtain ⟨n,hn⟩ := exists_nat_gt ((c-(e/θ+ε))/δ)
    apply fail
    exact (iterate n).mono (by linarith only [(div_lt_iff₀ pd).mp hn])
  intro a ε he
  obtain ⟨s,hs⟩ := close _ (half_pos he) a _ (half_pos he)
  refine ⟨s,?_⟩
  filter_upwards [hs] with u ⟨b,hb,le⟩
  exact ⟨b,hb,by linarith only [le]⟩

end RampGeo.Split
end
