import RH.Analysis.PrimeCounts.PrimeSum
import RH.Analysis.Windows.DirectDirichlet

/-! A single prime p contributes dLog p at every use of the window.
An extension D of this very series is supplied by Ordinary.weighted.
The sum at the real radius ‖z‖ permits the interchange of the two sums. -/
noncomputable section
open Finset OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk

/-- Both facts are supplied by a single witness of Ordinary.weighted. -/
structure PrimeExtension where
  value : ℂ → ℂ
  analytic : ∀ s : ℂ, 1/2 < s.re →
    AnalyticAt ℂ (fun w => value w - Ordinary.residue s / (w-s)) s
  series : ∀ s : ℂ, 1 < s.re →
    HasSum (fun p : Nat.Primes => (dLog p:ℂ) * Complex.exp ((1-s)*Real.log p.val)) (value s)

theorem primeExtension_exists : Nonempty PrimeExtension := by
  obtain ⟨D,ha,hs⟩ := Ordinary.weighted
  exact ⟨⟨D,ha,fun s h => (hs s h).2⟩⟩

namespace PrimePoles

lemma atomGenerator (y : ℝ) (z : ℂ) :
    HasSum (fun i : ℕ => (atom y i : ℂ) * z^i) (Complex.exp ((z-1)*(y:ℂ))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((y:ℂ)*z)).mul_left
    (Complex.exp (-(y:ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add, show -(y:ℂ)+y*z=(z-1)*y by ring] at h
  refine h.congr_fun fun i => ?_
  simp only [atom, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
  ring

lemma cutGenerator (y : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (cut y k : ℂ) * z^k) (Complex.exp ((z-1)*(y:ℂ))/(1-z)) := by
  have h := atomGenerator y z
  have d := hasSum_geometric_of_norm_lt_one hz
  have e := hasSum_sum_range_mul_of_summable_norm h.summable.norm d.summable.norm
  rw [h.tsum_eq,d.tsum_eq,← div_eq_mul_inv] at e
  refine e.congr_fun fun k => ?_
  rw [cut, Complex.ofReal_sum, Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma winGenerator (y d : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (win y d k : ℂ) * z^k)
      (Complex.exp ((z-1)*(y:ℂ)) * ((1-Complex.exp ((z-1)*(d:ℂ)))/(1-z))) := by
  have h := (cutGenerator y hz).sub (cutGenerator (y+d) hz)
  rw [Complex.ofReal_add,mul_add,Complex.exp_add,← sub_div,← mul_one_sub,
    mul_div_assoc] at h
  exact h.congr_fun fun k => by rw [win,Complex.ofReal_sub,sub_mul]

/-- Interchanging the two sums uses only nonnegativity and the row identity
at z and at the real point ‖z‖. -/
lemma generator_of_nonneg {ι : Type*} {f : ι → ℕ → ℝ} {g : ℂ → ι → ℂ} {A : ℂ → ℂ}
    (hf : ∀ n k, 0 ≤ f n k)
    (rows : ∀ z : ℂ, ‖z‖ < 1 → ∀ n, HasSum (fun k => (f n k : ℂ) * z^k) (g z n))
    (outer : ∀ z : ℂ, ‖z‖ < 1 → HasSum (g z) (A z))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => ((∑' n, f n k : ℝ) : ℂ) * z^k) (A z) := by
  let F : ι × ℕ → ℂ := fun p => (f p.1 p.2 : ℂ) * z^p.2
  have radius : ‖(‖z‖:ℂ)‖ < 1 := by simpa using hz
  have total : Summable F := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg fun p => norm_nonneg (F p)).mpr
      ⟨fun n => (rows z hz n).summable.norm, ?_⟩
    apply Complex.summable_ofReal.mp
    apply (outer _ radius).summable.congr
    intro n
    rw [Complex.ofReal_tsum,←(rows _ radius n).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf _ _),
      norm_pow,Complex.ofReal_mul,Complex.ofReal_pow]
  have h := total.prod_symm.prod.hasSum
  have e : (∑' k, ∑' n, F (n,k)) = A z := by
    change (∑' k, ∑' n, (f n k : ℂ) * z^k) = A z
    rw [Summable.tsum_comm (f:=fun n k => (f n k : ℂ) * z^k) total]
    exact (tsum_congr (fun n => (rows z hz n).tsum_eq)).trans (outer z hz).tsum_eq
  rw [← e]
  refine h.congr_fun fun k => ?_
  rw [Complex.ofReal_tsum,←tsum_mul_right]
  rfl

end PrimePoles

theorem primeRawGenerator (D : PrimeExtension)
    {α c u : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hu : 0 ≤ u)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (primeSum α c u k : ℂ) * z^k)
      (Complex.exp ((α:ℂ)*(z-1)*u) * ((1-Complex.exp ((α:ℂ)*(z-1)*c))/(1-z)) *
        D.value (1-(α:ℂ)*(z-1))) := by
  let v (w : ℂ) := (α:ℂ)*(w-1)
  let P (w : ℂ) := Complex.exp (v w*u) * ((1-Complex.exp (v w*c))/(1-w))
  let h (w : ℂ) (p : Nat.Primes) := (dLog p : ℂ) *
    Complex.exp (v w*(Real.log p.val : ℂ))
  refine PrimePoles.generator_of_nonneg
    (f:=fun (p : Nat.Primes) k => dLog p * win (α*(Real.log p.val+u)) (α*c) k)
    (g:=fun w p => P w * h w p)
    (A:=fun w => P w * D.value (1-v w))
    ?_ ?_ ?_ hz
  · intro p k
    have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.prop.one_lt.le
    have hl := Real.log_nonneg hp
    have hw : 0 ≤ dLog p := mul_nonneg (div_nonneg (sub_nonneg.mpr hp) (sq_nonneg _)) hl
    exact mul_nonneg hw
      (win_nn (mul_nonneg ha.le (add_nonneg hl hu)) (mul_nonneg ha.le hc) k)
  · intro w hw p
    have e := (PrimePoles.winGenerator (α*(Real.log p.val+u)) (α*c) hw).mul_left (dLog p : ℂ)
    simp only [Complex.ofReal_mul, Complex.ofReal_add] at e
    rw [show (w-1)*((α:ℂ)*((Real.log p.val : ℂ)+u)) =
          v w*(Real.log p.val : ℂ)+v w*u by unfold v;ring,
        show (w-1)*((α:ℂ)*c) = v w*c by unfold v;ring,Complex.exp_add] at e
    convert e using 1
    · funext k
      rw [Complex.ofReal_mul,mul_assoc]
    · unfold P h
      ring
  · intro w hw
    have hv : 1 < (1-v w).re := by
      simp only [v,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re,zero_mul,sub_zero]
      exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _
        (mul_neg_of_pos_of_neg ha (sub_neg.mpr ((Complex.re_le_norm w).trans_lt hw))))
    simpa only [sub_sub_cancel] using (D.series _ hv).mul_left (P w)

theorem primeGenerator (D : PrimeExtension) {α c u : ℝ} (ha : 0 < α) (hc : 0 ≤ c)
    (hu : 0 ≤ u) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => ((primeSum α c u k : ℂ) - (c:ℂ)) * z^k)
      (Complex.exp ((α:ℂ)*(z-1)*u) * ((1-Complex.exp ((α:ℂ)*(z-1)*c))/(1-z)) *
        D.value (1-(α:ℂ)*(z-1)) - (c:ℂ)/(1-z)) := by
  have e := (primeRawGenerator D ha hc hu hz).sub
    ((hasSum_geometric_of_norm_lt_one hz).mul_left (c:ℂ))
  rw [← div_eq_mul_inv] at e
  exact e.congr_fun fun k => sub_mul _ _ _

end Disk
