import RH.IntegerTest.Rows.Checked
import RH.Analysis.FromIntegerTest
import RH.Primes.Rounding.CodeSeparate
import RH.Primes.Rounding.Proof
import RH.Analysis.PrimeCounts.PrimeBound
import RH.Primes.Intervals.DilationHit
import Mathlib.Algebra.Order.Floor.Div

/-! Additional checks of the order of the choices in Section 2.
The input exponent is the one computed by the construction. The strict comparison with log q + b/m implies the
integer criterion in the main proof. We also use the strict comparison to
verify the interval count in the abstract. These checks are not premises of
the proof of the Riemann hypothesis. -/

namespace Manuscript
open ResidueGrowth OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The exponent is chosen before either interval list. -/
def large (J A t : ℕ) : Prop :=
  2 ≤ 1000003^t ∧ max A (max (1000003^200) ((2000*J)^2)) ≤ (1000003:ℕ)^t

/-- A sample may depend on both interval lists. -/
def admitsSample (J A t : ℕ) : Prop :=
  let b := (1000003:ℕ)^t
  let m := b^J
  ∀ H, DilationGrid.Test b m A H →
    ∀ L I, coded 1000003 b m L I →
      ∃ s ∈ DilationGrid.stations A 1000003 b m H,
        growth I (Xval b m) s < limitAt 1000003 b m

/-- The arithmetic branch gives a strict bound for one explicit choice per pair. -/
theorem arithmetic_family (J : ℕ) (hj : 100000 ≤ J) (A : ℕ) (ha : 0 < A) :
    large J A (Ordinary.start J A) ∧ admitsSample J A (Ordinary.start J A) := by
  obtain ⟨hb,room⟩ := Grid.scale_ready J A
  have good : Grid.Good A 1000003 (Ordinary.base J A) ((Ordinary.base J A)^J)
      (Ordinary.start J A) := Ordinary.checked_from_tables hj ha
  refine ⟨⟨hb,room⟩,?_⟩
  unfold Ordinary.base Ordinary.q at good
  intro H test L I data
  obtain ⟨i,mem,hi,hd,_⟩ := Grid.every (t := Ordinary.start J A)
    (by decide : 1 < (1000003:ℕ)) rfl test data
  obtain ⟨site,fee⟩ := good i mem
  refine ⟨_,(Grid.stationsFor_ok _ _ _ _ hi _).mp site,?_⟩
  rw [Grid.amount, Grid.quote_ok _ _ hd] at fee
  exact fee

/-- The arithmetic and analytic parts use precisely the same integer comparison. -/
theorem bound_on_nearest_zero (h : Grid.AllNatural) : Disk.NearestBound :=
  Disk.nearest_of_wave h Disk.PrimePoles.translated_bound

end Manuscript

/-! Restoring both endpoints of each shifted cell, uniformly in the sample. -/
namespace Manuscript
open ResidueGrowth OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Real Finset Round
open private Round.weight_bound from RH.Primes.Rounding.Proof
open private Disk.primeWeight from RH.Analysis.PrimeCounts.PrimeBound

/-- A right endpoint may be the first mark of the next period. -/
private lemma near_mark {B r x : ℝ} {n t : ℕ} {g : Mesh B n}
    {a : Fin n → ℤ} {L I : Band} (ha : ShiftTable.Valid t a)
    (hout : g.Lifted a 1 L) (hin : g.Lifted a r I) (hr : 0 < r)
    (hx : exp x ∈ L.carrier) (hx' : exp x ∉ I.carrier) :
    ∃ k ∈ Icc (-(t:ℤ)) (t:ℤ), ∃ j, |x - g.left j k| ≤ log r := by
  obtain ⟨u,hu,hx⟩ := L.mem_carrier.mp hx
  obtain ⟨i,rfl⟩ := (hout u).mp hu
  simp only [Set.mem_Icc,mul_one,div_one,exp_le_exp] at hx
  have hk := ha i
  by_cases h : g.left i (a i) + log r ≤ x
  · have h' : g.right i (a i) - log r < x := by
      apply lt_of_not_ge
      intro hright
      apply hx'
      refine I.interval_subset ((hin _).mpr ⟨i,rfl⟩) ?_
      rw [← exp_le_exp,exp_add,exp_log hr] at h
      rw [← exp_le_exp,exp_sub,exp_log hr] at hright
      exact ⟨h,hright⟩
    obtain ⟨j,k,hk',he⟩ := g.right_eq_left i (a i)
    refine ⟨k,mem_Icc.mpr (by omega),j,?_⟩
    rw [← he,abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith only [h']
  · refine ⟨a i,mem_Icc.mpr ⟨hk.1,hk.2.le⟩,i,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith only [h]

/-- Each period accounts for at most one restored prime, regardless of the cell count. -/
private lemma count_restored {n t : ℕ} {B δ s X : ℝ} {g : Mesh B n}
    {a : Fin n → ℤ} {L I : Band} (ha : ShiftTable.Valid t a)
    (hout : g.Lifted a 1 L) (hin : g.Lifted a (1+δ) I)
    (hs : 0 < s) (hX : 0 < X) (hδ : 0 < δ)
    (hd : g.Disperses (L.primes (s/X) \ I.primes (s/X)) (fun p => log p.val - log X) δ) :
    (L.primes (s/X) \ I.primes (s/X)).card ≤ 2*t+1 := by
  let P := L.primes (s/X) \ I.primes (s/X)
  have htrim : log (1+δ) ≤ 3*δ := by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+δ),hδ]
  let K := Icc (-(t:ℤ)) (t:ℤ)
  let near (k : ℤ) := P.filter fun p =>
    ∃ i, |log p.val - log X + log s - g.left i k| ≤ log (1+δ)
  have cover : P ⊆ K.biUnion near := by
    intro p hp
    refine mem_biUnion.mpr ?_
    obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
    rw [Band.mem_primes] at hp₁ hp₂
    have eq : exp (log p.val - log X + log s) = s / X * p.val := by
      rw [exp_add,exp_sub,exp_log (by exact_mod_cast p.property.pos),exp_log hX,exp_log hs]
      ring
    obtain ⟨k,hk,hnear⟩ := near_mark ha hout hin (by positivity) (eq.symm ▸ hp₁) (eq.symm ▸ hp₂)
    exact ⟨k,hk,mem_filter.mpr ⟨hp,hnear⟩⟩
  have one (k) : (near k).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro p hp q hq
    obtain ⟨hp,i,hip⟩ := mem_filter.mp hp
    obtain ⟨hq,j,hjq⟩ := mem_filter.mp hq
    exact hd (log s) k p hp q hq i j (hip.trans htrim) (hjq.trans htrim)
  calc
    P.card ≤ ∑ k ∈ K, (near k).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _k ∈ K, 1 := sum_le_sum fun k _ => one k
    _ = 2*t+1 := by
      simp only [sum_const,smul_eq_mul,mul_one,K,Int.card_Icc]
      omega

/-- Both the sample and the scaled prime lie between 1/b and b. -/
private lemma prime_range {b X s p : ℝ} (hb : 0 < b) (hX : 0 < X)
    (hp : 0 < p) (hs : s ∈ Set.Icc (1/b) b)
    (hv : s / X * p ∈ Set.Icc (1/b) b) :
    X / b^2 ≤ p ∧ p ≤ X * b^2 := by
  obtain ⟨lo,hi⟩ := hv
  rw [div_mul_eq_mul_div,le_div_iff₀ hX] at lo
  rw [div_mul_eq_mul_div,div_le_iff₀ hX] at hi
  have l := lo.trans (mul_le_mul_of_nonneg_right hs.2 hp.le)
  have h := (mul_le_mul_of_nonneg_right hs.1 hp.le).trans hi
  rw [one_div,inv_mul_le_iff₀ hb] at l h
  rw [div_le_iff₀ (by positivity)]
  constructor <;> linarith only [l,h]

private lemma total_loss {b m : ℝ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    3*b * (b^3 / (m^2*b^100)) < 1/(8*m) := by
  have hb' : 0 < b := by linarith
  have hm' : 0 < m := by linarith
  have h : 24 < b^96*m := calc
    (24:ℝ) < 2^5 := by norm_num
    _ ≤ b^5 := by gcongr
    _ ≤ b^96 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ b^96*m := le_mul_of_one_le_right (by positivity) hm
  field_simp
  linarith only [h]

/-- The full band may include both endpoints. Shared endpoints count only once. -/
theorem full_cells_lt {q J A b t : ℕ} (hq : 1 < q) (hJ : 100000 ≤ J)
    (hb : b = q^t) (hcut : roundCut q J A ≤ b)
    {s : ℝ} (hs : s ∈ Set.Icc (1/(b:ℝ)) b)
    {L I : Band} (data : coded q b (b^J) L I) :
    growth L (Xval b (b^J)) s < growth I (Xval b (b^J)) s + 1/(8*((b^J:ℕ):ℝ)) := by
  let m := b^J
  let X := Xval b m
  let P := L.primes (s/X) \ I.primes (s/X)
  obtain ⟨_,hqb,hf,hD,_,_,_,hgap⟩ := fits_at hq hJ hcut
  have bp := zero_lt_one.trans hf.one_lt
  have mp : 0 < (m:ℝ) := hf.m_pos
  have xp : 0 < X := mul_pos (pow_pos mp _) (pow_pos bp _)
  have sp : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  obtain ⟨hl,g,a,hg,ha,hout,hin⟩ := data
  have rangeP (p) (hp : p ∈ P) : X / (b:ℝ)^2 ≤ p.val ∧ p.val ≤ X * (b:ℝ)^2 :=
    prime_range bp xp (by exact_mod_cast p.property.pos) hs
      (hl.subset (L.mem_primes.mp (mem_sdiff.mp hp).1))
  have hd := code_disperses g (m^4) (m^4) hg.codes P
    (fun p hp => by exact_mod_cast (rangeP p hp).2.trans_lt hD) hgap X
  have count : P.card ≤ 2*t+1 :=
    count_restored ((ShiftTable.valid_iff g hb).mpr ha) hout hin sp xp hf.trim_pos hd
  have ht : t < b := by
    rw [hb]
    exact Nat.lt_pow_self hq
  have small : 2*(t:ℝ)+1 ≤ 3*(b:ℝ) := by exact_mod_cast (show 2*t+1 ≤ 3*b by omega)
  have sub : I.primes (s/X) ⊆ L.primes (s/X) :=
    fun _ hp => L.mem_primes.mpr (hl.core_subset (I.mem_primes.mp hp))
  rw [add_comm,← sub_lt_iff_lt_add, growth,growth,Band.weight,Band.weight,← sum_sdiff_eq_sub sub]
  calc
    ∑ p ∈ P, dLog p ≤ ∑ _p ∈ P, (b:ℝ)^3 / X := sum_le_sum fun p hp =>
      (Disk.primeWeight p).2.1.trans (Round.weight_bound bp xp hf.log_bound (rangeP p hp))
    _ = (P.card:ℝ) * ((b:ℝ)^3 / X) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*(t:ℝ)+1) * ((b:ℝ)^3 / X) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ ≤ 3*b * ((b:ℝ)^3 / X) := mul_le_mul_of_nonneg_right small (by positivity)
    _ < _ := total_loss (by exact_mod_cast (show 2 ≤ b by omega))
      (by exact_mod_cast (show 1 ≤ m from Nat.cast_pos.mp mp))

/-- The comparison at the fixed base of the arithmetic construction. -/
theorem full_cells {J A b t : ℕ} (hJ : 100000 ≤ J)
    (hb : b = 1000003^t) (hcut : Round.roundCut 1000003 J A ≤ b)
    {s : ℝ} (hs : s ∈ Set.Icc (1/(b:ℝ)) b)
    {L I : Band} (data : coded 1000003 b (b^J) L I) :
    growth L (Xval b (b^J)) s ≤ growth I (Xval b (b^J)) s + 1/(8*((b^J:ℕ):ℝ)) :=
  (full_cells_lt (by decide) hJ hb hcut hs data).le

end Manuscript

namespace Manuscript
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open DilationGrid
open private inside from RH.Primes.Grid.GridBands

/-- Suppose every admissible union has a sample. If K consists of intervals
with no sample, then the number of intervals in K is less than v / A. -/
theorem few_bad_bins {A q b m n : ℕ} {τ : ℝ} {P : ℝ → Prop} {K : Finset ℕ}
    (hA : 0 < A) (hb : 2 ≤ b) (hm : 2 ≤ m) (hτ : 1 < τ)
    (hw : 4 / (A : ℝ) ≤ Real.log τ) (hn : τ^n ≤ (b : ℝ))
    (sample : ∀ H, DilationGrid.Test b m A H → H.carrier ⊆ Set.Icc 1 (b : ℝ) →
      ∃ s ∈ DilationGrid.stations A q b m H, P s)
    (hK : K ⊆ Finset.range n)
    (bad : ∀ j ∈ K, ¬ ∃ s ∈ DilationGrid.net A q b m,
      (s : ℝ) ∈ Set.Icc (τ^j) (τ^(j+1)) ∧ P s) :
    A * K.card < Nat.log 2 m := by
  classical
  by_contra! many
  -- Select exactly ⌈v/A⌉ bad bins, with v = ⌊log₂ m⌋.
  let v := Nat.log 2 m
  have hv : 0 < v := Nat.log_pos (by decide) hm
  have hav : v ≤ A * v := le_mul_of_one_le_left hv.le hA
  obtain ⟨I, sub, size⟩ := Finset.exists_subset_card_eq ((ceilDiv_le_iff_le_mul hA).mpr many)
  have base : 1 / (b : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by positivity)
  have top (j : ↥I) : τ^(j.val+1) ≤ (b : ℝ) :=
    (pow_le_pow_right₀ hτ.le (Finset.mem_range.mp (hK (sub j.property)))).trans hn
  have pick (j : ↥I) : ∃ z ∈ ladder b A,
      τ^j.val ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ τ^(j.val+1) := by
    refine inside (by omega) hA (base.trans (one_le_pow₀ hτ.le)) (top j)
      (pow_lt_pow_right₀ hτ (Nat.lt_succ_self _)) ?_
    rw [pow_succ, Real.log_mul (by positivity) (by positivity)]
    simpa only [add_sub_cancel_left] using hw
  choose z hz hl hlt hr using pick
  -- Touching bin endpoints still separate two positive-length intervals.
  have sep {i j : ↥I} (h : i < j) : (z i).2 ≤ (z j).1 :=
    (hr i).trans ((pow_le_pow_right₀ hτ.le (show i.val+1 ≤ j.val from h)).trans (hl j))
  have inj : Function.Injective z := by
    have mono : StrictMono (fun i => (z i).1) := fun i _ h => (hlt i).trans_le (sep h)
    exact fun _ _ h => mono.injective (congrArg Prod.fst h)
  let H : Band := {
    intervals := Finset.univ.image z
    pos := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact lt_of_lt_of_le (by positivity) (hl i)
    lt := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hlt i
    separated := by
      intro x hx y hy hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact (lt_or_gt_of_ne (ne_of_apply_ne z hne)).imp sep sep }
  have locate {s : ℝ} (hs : s ∈ H.carrier) :
      ∃ i : ↥I, s ∈ Set.Icc (τ^i.val) (τ^(i.val+1)) := by
    obtain ⟨x, hx, l, r⟩ := H.mem_carrier.mp hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, (hl i).trans l, r.trans (hr i)⟩
  have box : H.carrier ⊆ Set.Icc 1 (b : ℝ) := by
    intro s hs
    obtain ⟨i, l, r⟩ := locate hs
    exact ⟨(one_le_pow₀ hτ.le).trans l, r.trans (top i)⟩
  have card : H.card = v ⌈/⌉ A := by
    simpa only [Band.card, H, Finset.card_image_of_injective _ inj,
      Finset.card_univ, Fintype.card_coe] using size
  have test : Test b m A H := by
    refine ⟨box.trans (Set.Icc_subset_Icc_left base), ?_, ?_, ?_⟩
    · rw [card]
      exact (ceilDiv_le_iff_le_mul hA).mp le_rfl
    · rw [card]
      exact ((ceilDiv_le_iff_le_mul hA).mpr hav).trans hav
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hz i
  obtain ⟨_, ⟨hs, s, net, rfl⟩, good⟩ := sample H test box
  obtain ⟨i, hi⟩ := locate hs
  exact bad i.val (sub i.property) ⟨s, net, hi, good⟩

end Manuscript

namespace Manuscript
open ResidueGrowth OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

private lemma scale_formula (J b : ℕ) :
    Xval b (b^J) = (b:ℝ) ^ (2*J+100) := by
  rw [Xval, Nat.cast_pow, pow_add, mul_comm 2 J, pow_mul]

private lemma power_margin {b J : ℕ} {ε : ℝ}
    (hb : 2 ≤ b) (hp : 0 < ε) (hj : 26 ≤ (J:ℝ)*ε) :
    (b:ℝ)/(↑(b^J:ℕ):ℝ) + 1/(8*(↑(b^J:ℕ):ℝ)) <
        Xval b (b^J) ^ (-(1:ℝ)/2+ε) := by
  have h : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have bt : 0 < (b:ℝ) := by linarith
  rw [scale_formula, ← Real.rpow_natCast_mul bt.le, Nat.cast_pow]
  calc
    _ < (b:ℝ)^2 / (b:ℝ)^J := by
      field_simp
      nlinarith
    _ = (b:ℝ) ^ ((2:ℝ) - (J:ℝ)) := by
      rw [Real.rpow_sub bt, Real.rpow_two, Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ b)
      push_cast
      nlinarith

private lemma interval_width {J A : ℕ} {ε : ℝ}
    (hJ : 100000 ≤ J) (hA : 0 < A) (hp : 0 < ε) (he : ε < 1/2)
    (h : 2*(J:ℝ) ≤ (A:ℝ)*ε) : 4/(A:ℝ) ≤ Real.log (1+ε) := by
  have j : (100000:ℝ) ≤ J := by exact_mod_cast hJ
  have a : 0 < (A:ℝ) := by exact_mod_cast hA
  calc
    _ ≤ ε / 2 := by apply (div_le_iff₀ a).mpr; nlinarith
    _ ≤ 1 - (1+ε)⁻¹ := by field_simp; nlinarith
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by positivity)

private lemma fraction {A b J n k : ℕ} {ε : ℝ}
    (hJ : 100000 ≤ J) (hA : 0 < A) (hb : 2 ≤ b) (hp : 0 < ε) (he : ε < 1/2)
    (ha : 2*(J:ℝ) ≤ (A:ℝ)*ε) (last : (b:ℝ) < (1+ε)^(n+1))
    (few : A * k < Nat.log 2 (b^J)) : (k:ℝ) < ε*n := by
  have bound : b < 2^(n+1) := by
    have : (b:ℝ) < 2^(n+1) := lt_of_lt_of_le last
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
    exact_mod_cast this
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => by subst n; norm_num at bound; omega
  have bp : 0 < b := by omega
  have v : Nat.log 2 (b^J) < (n+1)*J :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr (by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left bound (by omega))
  have bound' : A * k < 2 * J * n := by
    apply (few.trans v).trans_le
    calc
      _ ≤ (2*n)*J := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ A)
  have h : (A:ℝ) * k < 2 * J * (n:ℝ) := by exact_mod_cast bound'
  rw [← mul_assoc]
  exact h.trans_le (mul_le_mul_of_nonneg_right ha (by positivity))

/-- A missing interval contains no rational station passing the bound.
The full cells are closed, so the same bound holds for the half-open union. -/
def primeBound (J A n N : ℕ) (ε : ℝ) : Prop :=
  let b := Ordinary.base J A
  let m := b^J
  let X := Xval b m
  (N:ℝ) < X ∧ X ^ (↑(2*J+100:ℕ):ℝ)⁻¹ = b ∧
  ∀ L I, coded 1000003 b m L I →
    ∀ K ⊆ Finset.range n, (∀ j ∈ K,
      ¬ ∃ s ∈ DilationGrid.net A 1000003 b m,
        (s:ℝ) ∈ Set.Icc ((1+ε)^j) ((1+ε)^(j+1)) ∧
        growth L X s < Real.log 1000003 + X ^ (-(1:ℝ)/2+ε)) →
      (K.card:ℝ) < ε*n

/-- The scale is independent of all the shifts. -/
theorem prime_intervals {J A n N : ℕ} {ε : ℝ}
    (hJ : 100000 ≤ J) (hp : 0 < ε) (he : ε < 1/2)
    (hj : 26 ≤ (J:ℝ)*ε) (ha : 2*(J:ℝ) ≤ (A:ℝ)*ε) (hN : N ≤ A)
    (hn : (1+ε)^n ≤ (Ordinary.base J A:ℝ))
    (last : (Ordinary.base J A:ℝ) < (1+ε)^(n+1)) :
    primeBound J A n N ε := by
  let b := Ordinary.base J A
  have hA : 0 < A := by
    by_contra! e
    have : (100000:ℝ) ≤ J := by exact_mod_cast hJ
    rw [Nat.eq_zero_of_le_zero e, Nat.cast_zero] at ha
    linarith
  have hb : 2 ≤ b := (Grid.scale_ready J A).1
  have cut : Round.roundCut 1000003 J A ≤ b := (Grid.scale_ready J A).2
  have bp : 0 < b := by omega
  have hm : 2 ≤ b^J := hb.trans (Nat.le_self_pow (by omega) _)
  have eq : b = 1000003 ^ Ordinary.start J A := rfl
  obtain ⟨largeB, good⟩ := arithmetic_family J hJ A hA
  have room : N ≤ b := hN.trans (max_le_iff.mp largeB.2).1
  change (N:ℝ) < Xval b (b^J) ∧ Xval b (b^J) ^ (↑(2*J+100:ℕ):ℝ)⁻¹ = b ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [scale_formula]
    have h := pow_lt_pow_right₀ (show (1:ℝ) < b by exact_mod_cast (show 1 < b by omega))
      (show 1 < 2*J+100 by omega)
    rw [pow_one] at h
    exact (Nat.cast_le.mpr room).trans_lt h
  · rw [scale_formula, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  · intro L I data K sub bad
    apply fraction hJ hA hb hp he ha last
    refine few_bad_bins (q := 1000003) (P := fun s =>
      growth L (Xval b (b^J)) s < Real.log 1000003 + Xval b (b^J) ^ (-(1:ℝ)/2+ε))
      hA hb hm (by linarith) (interval_width hJ hA hp he ha) hn ?_ sub bad
    intro H test _
    obtain ⟨s, hs, low⟩ := good H test L I data
    refine ⟨s,hs,?_⟩
    have upper := full_cells hJ eq cut (test.subset hs.1) data
    have tmp : growth I (Xval b (b^J)) s < Real.log 1000003 + (b:ℝ)/(↑(b^J:ℕ):ℝ) := by
      simpa only [limitAt, Nat.cast_ofNat] using
        (show growth I (Xval b (b^J)) s < limitAt 1000003 b (b^J) from low)
    refine (upper.trans_lt (add_lt_add_left tmp _)).trans ?_
    rw [add_assoc]
    exact add_lt_add_right (power_margin hb hp hj) _

private lemma eventually_past (b : ℕ) (ε : ℚ) (hp : 0 < ε) :
    ∃ n : ℕ, (b : ℚ) < (1+ε)^(n+1) := by
  have one : 1 < 1+ε := by linarith
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (b:ℚ) one
  exact ⟨n,h.trans_le (pow_le_pow_right₀ one.le (Nat.le_succ _))⟩

/-- Count the intervals using rational comparisons only. -/
def intervals (b : ℕ) (ε : ℚ) (hp : 0 < ε) : ℕ :=
  Nat.find (eventually_past b ε hp)

/-- The two integer inputs in the corollary and the exact number of
whole intervals at the exponent produced by the arithmetic construction. -/
theorem prescribed_intervals (N : ℕ) (ε : ℚ) (hp : 0 < ε) (he : ε < 1/2) :
    let J := max 100000 ⌈26/ε⌉₊
    let A := max N ⌈(2:ℚ)*J/ε⌉₊
    let b := Ordinary.base J A
    primeBound J A (intervals b ε hp) N ε := by
  let J := max 100000 ⌈26/ε⌉₊
  let A := max N ⌈(2:ℚ)*J/ε⌉₊
  let b := Ordinary.base J A
  let n := intervals b ε hp
  have hJ : (26:ℚ) ≤ J*ε := (div_le_iff₀ hp).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hA : (2:ℚ)*J ≤ A*ε := (div_le_iff₀ hp).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have lo : (1+ε)^n ≤ (b:ℚ) := by
    cases e : n with
    | zero =>
      rw [pow_zero]
      exact_mod_cast (show 1 ≤ b from le_trans (by decide) (Grid.scale_ready J A).1)
    | succ k =>
      exact not_lt.mp (Nat.find_min (eventually_past b ε hp) (show k < n by omega))
  have hi : (b:ℚ) < (1+ε)^(n+1) := Nat.find_spec (eventually_past b ε hp)
  refine prime_intervals (J := J) (A := A) (n := n) (le_max_left _ _) ?_ ?_ ?_ ?_ (le_max_left _ _) ?_ ?_
  · exact_mod_cast hp
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr he
  · exact_mod_cast hJ
  · exact_mod_cast hA
  · exact_mod_cast lo
  · exact_mod_cast hi

end Manuscript

#print axioms Manuscript.arithmetic_family
#print axioms Manuscript.prescribed_intervals
#print axioms Manuscript.bound_on_nearest_zero

-- The last complete interval ends at (5/4)^12.
example : Manuscript.intervals 16 (1/4) (by norm_num) = 12 := by decide +kernel
