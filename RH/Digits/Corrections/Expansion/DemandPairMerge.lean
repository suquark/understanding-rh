module
public import RH.Digits.Recovery.Low.PairedSites
public import RH.Digits.Corrections.Expansion.MergeObs
import all RH.Digits.Corrections.Expansion.MergeObs
import RH.Prices.Views.Basic
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor PriceDescent.Window
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams} {Ω : Type*} {G : Filter Ω}

lemma FiniteDigit.mono {Q : DigitPrime K} {J : Ice G (ZMod Q.q)}
    {C C' : ℕ} {s : Scale Q.q sa} {d : Digit s}
    {E : Type} [Finite E] {V : View Plane E}
    {ι : Type} [Fintype ι] {lows : ι → Low Q E} {n : ℕ} {o z : Fin n → E → 𝓞 K}
    (h : FiniteDigit Q C d V lows o z J) (hC : C ≤ C') :
    FiniteDigit Q C' d V lows o z J where
  listed := h.listed
  source := h.source
  low := h.low.mono le_rfl (pow_le_pow_right₀ (by exact_mod_cast s.m_pos) (Nat.mul_le_mul_left 100 hC))
  height i e σ := (h.height i e σ).trans (by
    have := d.one_le_log_R
    split <;> gcongr)
  tag := h.tag
  balance := h.balance
  peel := h.peel

namespace Clock.Upgrade
local notation "far" => (1000 : ℝ) • axis
local notation "far'" => (-1000 : ℝ) • axis
variable {n : ℕ} {E : Type} {V : View Plane E}
variable {Q : DigitPrime K} {J : Ice G (ZMod Q.q)} {s : Scale Q.q sa} {C : ℕ}

theorem merge_exact [Finite E] {ι : Type} [Fintype ι] {lows : ι → Low Q E}
    {o : Sig n E (𝓞 K)}
    (book : DigitLabels.Printed V) (points : LowPoints s.L lows)
    (sz : Size Q s C)
    (d : Digit s) (hd : ¬ d.low)
    (margin : Q.C + (Real.log d.R) ^ C + Real.log 2 ≤ (Real.log d.R) ^ (D C))
    (height : ∀ i e, WidthLE (o i e) ((Real.log d.R) ^ C))
    (bank : SeedBank K n E)
    (valid : bank.Seen Q.q s.m C V o)
    (corr : bank.W → Sig n E (𝓞 K))
    (hc : ∀ a j, Correct Q d sz.B V lows (bank.w a j) (corr a j))
    (low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (100*D C)))
    (balance : DigitFee d n J → J.balance Q d (V.withLows lows) o (fun u => J.center V u + charge lows) (n * (4 / d.R))) :
    let total (i : Fin n) := ∑ a, scramble (bank.perm a) (corr a) i
    let z (i : Fin n) := Q.step d.j • o i - total i
    FiniteDigit Q (D C) d V lows o z J := by
  intro total z
  refine ⟨book, ⟨points⟩, low, ?_, ?_, balance, ?_⟩
  · intro i e
    rw [ite_eq_right hd, one_mul]
    have wt : WidthLE (total i e) (d.j * Q.c) := by
      rw [← sub_add_cancel (d.j * Q.c) (sz.B : ℝ)]
      simp only [total, Finset.sum_apply]
      refine WidthLE.sum_of_card (fun a _ => (hc a _).width _) ?_
      rw [Finset.card_univ]
      refine le_trans ?_ sz.poly_le
      exact_mod_cast valid.card_W
    refine (((Q.width_step d.j).mul (height i e)).sub wt).mono ?_
    have nonneg := pow_nonneg (zero_le_one.trans d.one_le_log_R) C
    rw [max_eq_left (by linarith only [nonneg, Q.C_pos])]
    linarith only [margin]
  · have ctrl : ∀ᶠ L : RowSet E (𝓞 K) in rowLists V (𝓞 K), ∀ a : bank.W, ∀ i j : Fin n,
        ∀ u ∈ ({far,far'} : Set Plane), (u,permEntry (𝓞 K) (bank.perm a) i j) ∈ L := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      let x := permEntry (𝓞 K) (bank.perm a) i j
      have hp : V.center.Holds far x :=
        (valid.perm_pos a).map (fun σ => if j = σ.symm i then 1 else 0)
      have hn : V.center.Holds far' x :=
        (valid.perm_neg a).map (fun σ => if j = σ.symm i then 1 else 0)
      filter_upwards [listRow hp, listRow hn] with L h₁ h₂
      intro u hu
      rcases hu with rfl | h
      · exact h₁
      · rw [Set.mem_singleton_iff.mp h]
        exact h₂
    have packets := eventually_all.mpr fun a => eventually_all.mpr fun j => (hc a j).tag
    obtain ⟨L,validL,hL,pc⟩ := ((listValid V (𝓞 K)).and (ctrl.and packets)).exists
    let _ := Fintype.ofFinite E
    let _ : Encodable E := Encodable.ofEquiv _ (Fintype.equivFin E)
    let x (a : bank.W) := Q.step d.j • bank.w a - corr a
    have eq : z = fun i => ∑ a, scramble (bank.perm a) (x a) i := by
      funext i
      dsimp only [z, total]
      rw [valid.eq, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [eq]
    intro _ res v hv
    exact FiniteCuts.late_middle (s:=s) (a:=lows) (V:=V) (rows:=L) x bank.perm
      (fun a i j => ⟨hL a i j _ (by simp),hL a i j _ (by simp)⟩)
      pc (fun a ha => validL a.1 a.2 ha) res v hv
  · intro i
    have perm (a : bank.W) :
        (V.withLows lows).Knows Q.q (Q.red (d.j + 1) ∘ scramble (bank.perm a) (corr a) i)
          (fun P => max (P 0) 0) :=
      knows_scramble
        ((valid.perm_pos a).mono (View.center_mono (V.le_withLows lows)))
        (fun j => (hc a j).peel) i
    have known := View.Knows.sum (s:=Finset.univ) (x:=fun a => Q.red (d.j+1) ∘ scramble (bank.perm a) (corr a) i) (fun a _ => perm a)
    refine (known.map Neg.neg).congr fun e => ?_
    simp only [z, total, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left,
      Finset.sum_apply, Function.comp_apply, map_neg, map_sum]

end Clock.Upgrade
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
