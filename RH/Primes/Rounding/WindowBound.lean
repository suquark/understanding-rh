import RH.Primes.Rounding.Affine
import RH.Primes.Rounding.Proof
import RH.Primes.Rounding.Sampling
import RH.Primes.Rounding.CodeCut
import RH.Primes.Rounding.CodeSeparate

open Finset Real
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
variable {ι : Type} {B R : ℝ} {N : ℕ}
open private mem_periods zero_mem_periods from RH.Primes.Rounding.Sampling

namespace Mesh
open private bounded_score expected_bound from RH.Primes.Rounding.Sampling
variable {P : Finset ι} {x w : ι → ℝ} {M δ : ℝ}

theorem fractional_at (g : Mesh B N) (hdisp : g.Disperses P x δ)
    (hR : 4 * B ≤ R) (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hMpos : 0 < M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {θ ε : ℝ} (hθ : 0 < θ) (T : Finset ℝ) (S : Set ℝ) (hS : ∀ s ∈ S, s ∈ T)
    (hcount : (T.card:ℝ) ≤ exp (θ * ε - N * (θ * M)^2)) {A : ℝ}
    (hbad : ∀ a : Fin N → ℤ, (∀ i, -R ≤ g.left i (a i) ∧ g.right i (a i) ≤ R) →
      ∃ s ∈ S, ∑ i, g.score P x w δ i (a i) (log s) ≤ A)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z + k * B) ≤ 1) :
    ∃ s ∈ S, (∑ p ∈ P, w p * (if |x p + log s| ≤ R / 2
          then W (x p + log s) else 0)) ≤
          A + ε + (2 * R / B * M + P.card * (M * (4 * (B / N)))) := by
  let K := periods B R
  have hK : K.Nonempty := ⟨0, zero_mem_periods g.period_pos hR⟩
  classical
  let U := T.filter (· ∈ S)
  have sizes : (U.card:ℝ) ≤ exp (θ * ε - (univ : Finset (Fin N)).card * (θ * M)^2) := by
    simp only [card_univ, Fintype.card_fin]
    exact le_trans (by exact_mod_cast card_filter_le (s:=T) (· ∈ S)) hcount
  have arith (a : Fin N → ℤ) (ha : ∀ i, a i ∈ K) :
      ∃ s ∈ U, ∑ i, g.score P x w δ i (a i) (log s) ≤ A := by
    obtain ⟨s,hs,hl⟩ := hbad a (by
      intro i
      obtain ⟨hl,hr⟩ := (mem_periods g.period_pos _).mp (ha i)
      obtain ⟨hl',hr'⟩ := g.bounds i (a i)
      exact ⟨hl.trans hl',hr'.trans hr⟩)
    exact ⟨s,mem_filter.mpr ⟨hS s hs,hs⟩,hl⟩
  obtain ⟨s,hs,hl⟩ := Fractional.direct univ hK
    (fun i k s => g.score P x w δ i k (log s)) (fun i k => W (g.left i k)) hθ
    (fun _ _ _ _ _ => bounded_score g hspace hMpos.le hw hδ.le _ _ _)
    (fun _ _ _ => hW _) (fun i => hprob _ K) arith sizes
  have hW' : ∀ z, W z ≤ 1 := fun z => by simpa using hprob z {0}
  have lip (a b) : W a ≤ W b + 2 * |a - b| :=
    by linarith only [hlip a b,abs_nonneg (a-b)]
  exact ⟨s,(mem_filter.mp hs).2,(expected_bound g hδ hR hW hW' lip hMpos.le hw hdisp (log s)).trans
    (add_le_add hl le_rfl)⟩

end Mesh
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Round
open private primeWindow smooth_support weight_bound from RH.Primes.Rounding.Proof
def FractionalBound (r b m q : ℕ) (H : Band) (w : Nat.Primes → ℝ) (A : ℝ) : Prop :=
  ∀ W : ℝ → ℝ, (∀ x, 0 ≤ W x) → (∀ x y, W x ≤ W y + |x-y|) →
    (∀ x (K : Finset ℤ), ∑ j ∈ K, W (x+j*log q) ≤ 1) →
      ∃ s ∈ DilationGrid.stations r q b m H,
        (∑' p, w p * (if |log p.val - log (Xval b m) + log s| ≤ log b / 2 then
          W (log p.val - log (Xval b m) + log s) else 0)) ≤ A + 1/(2*(m:ℝ))

private theorem affine_window {b m q N : ℕ} {δ : ℝ} (hq : 1 < (q : ℝ))
    (hf : Fits (log q) b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hw' : ∀ p, Xval b m / (b:ℝ)^2 ≤ (p.val:ℝ) → (p.val:ℝ) ≤ Xval b m * (b:ℝ)^2 →
      w p ≤ (b:ℝ)^3 / Xval b m)
    (hcode : let D := m^4; let Z := m^4; Xval b m * (b : ℝ)^2 < (D : ℝ) ∧ 0 < D ∧ 0 < Z ∧
      4 / (Z:ℝ) ≤ log q / N ∧ 6 * δ * ((D:ℝ) * exp (log q) * ((D:ℝ) * Z + 1)) < 1)
    {r : ℕ} (size : (DilationGrid.net r q b m).card ≤ m^24)
    {H : Band} (hH : H.carrier ⊆ Set.Icc (1/(b:ℝ)) b)
    {A : ℝ}
    (low : ∀ L core, RegularL b m q L core → Mesh.Coded b q N (m^4) δ L core →
      ∃ s ∈ DilationGrid.stations r q b m H, core.weight (s / Xval b m) w ≤ A) :
    FractionalBound r b m q H w A := by
  intro W hW hlip hprob
  let S := DilationGrid.stations r q b m H
  have hs : S ⊆ Set.Icc (1/(b:ℝ)) b := fun _ h => hH h.1
  let X := Xval b m
  let U := X * (b : ℝ) ^ 2
  let M := (b : ℝ) ^ 3 / X
  let x (p : Nat.Primes) := log p.val - log X
  have hb : 0 < (b : ℝ) := zero_lt_one.trans hf.one_lt
  have hX : 0 < X := mul_pos (pow_pos hf.m_pos _) (pow_pos hb _)
  have hU : 0 < U := by unfold U; positivity
  have hM : 0 < M := by unfold M; positivity
  have hN : 0 < N := by exact_mod_cast hf.n_pos
  have hB : 0 < log q := log_pos hq
  have hδ := hf.trim_pos
  -- Relevant sample: size, spacing, weights.
  obtain ⟨P, hcard, hP⟩ := primeWindow hb hX
  have hspace : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 1 / U ≤ |x p - x p'| := by
    intro p hp p' hp' hne
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact log_separation p.property.pos p'.property.pos ((hP _).mp hp).2 ((hP _).mp hp').2
      (fun he ↦ hne (Nat.Primes.coe_nat_injective he))
  have hbound : ∀ p ∈ P, w p ∈ Set.Icc 0 M := fun p hp ↦ ⟨hw p,
    hw' p ((hP _).mp hp).1 ((hP _).mp hp).2⟩
  -- Compare the sum of affine products on the given stations.
  have hmcard : N ≤ m ^ 100 := by exact_mod_cast hf.count
  let D := m^4
  let Z := m^4
  dsimp only at hcode
  obtain ⟨hD',hD,hZ,hmesh,hgap⟩ := hcode
  obtain ⟨g,hg⟩ := code_mesh hq hN hD hZ hmesh
  have hr : 1 < 1 + δ := by linarith
  have ht : log (1 + δ) ≤ δ := by linarith [log_le_sub_one_of_pos (zero_lt_one.trans hr)]
  have hdisp := code_disperses (δ := log (1 + δ)) g D Z hg.codes P
    (fun p hp => by exact_mod_cast (((hP _).mp hp).2.trans_lt hD')) (lt_of_le_of_lt (by gcongr) hgap) X
  have hs0 : ∀ s ∈ S, 0 < s := fun s h => lt_of_lt_of_le (by positivity) (hs h).1
  have hlog : ∀ s ∈ S, |log s| ≤ log b := by
    intro s h
    refine abs_le.mpr ⟨?_,log_le_log (hs0 s h) (hs h).2⟩
    simpa using log_le_log (by positivity) (hs h).1
  have hm := hf.m_pos
  let T := (DilationGrid.net r q b m).image (fun z : ℚ => (z:ℝ))
  have hST : ∀ s ∈ S, s ∈ T := by
    rintro s ⟨_,x,hx,rfl⟩
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hcount : (T.card:ℝ) ≤ (m:ℝ)^24 := by
    exact_mod_cast (show T.card ≤ m^24 from Finset.card_image_le.trans size)
  obtain ⟨s,h,upper⟩ := g.fractional_at hdisp hf.window (log_pos hr)
    (fun p hp p' hp' hne ↦ hf.width.trans_le (hspace p hp p' hp' hne))
    hM hbound (show 0 < 2 * (b:ℝ) * (m:ℝ) from by positivity)
    T S hST (hcount.trans hf.event_bd) (A := A) (by
      intro a ha
      obtain ⟨L,core,hreg,hout,hin,hscore⟩ := g.rationalCells hb (zero_lt_one.trans hq) ha hmcard hδ
        hf.small hf.buffer hf.loss
      obtain ⟨s,h,hlo⟩ := low L core hreg ⟨g,a,hg,ha,hout,hin⟩
      exact ⟨s,h,(hscore P hw (hs0 s h) hX).trans hlo⟩) W hW hlip hprob
  have herr : 2 * log b / log q * M + P.card * (M * (4 * (log q / N))) ≤
      1 / (2 * (m:ℝ)) / 2 := by
    refine le_trans ?_ hf.errors
    gcongr
  refine ⟨s,h,?_⟩
  rw [tsum_eq_sum (s := P)]
  · exact upper.trans (by linarith only [herr])
  · intro p hp
    rw [ite_eq_right, mul_zero]
    exact fun hv => hp ((hP p).mpr (smooth_support hf.one_lt hX (hlog s h)
      (by exact_mod_cast p.property.pos) hv))

end Round
open private Round.weight_bound from RH.Primes.Rounding.Proof

theorem fractional_bound_at (q J r : ℕ) (hq : 1 < q) (hJ : 100000 ≤ J) :
    ∀ b : ℕ, Round.roundCut q J r ≤ b → ∀ w : Nat.Primes → ℝ, (∀ p, 0 ≤ w p) →
      (∀ p, w p ≤ log p.val / p.val) →
      ∀ H : Band, H.carrier ⊆ Set.Icc (1/(b:ℝ)) b →
      ∀ A,
        PureCheck r b (b^J) q H w A → Round.FractionalBound r b (b^J) q H w A := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  intro b h w hw hw' H hH A low
  obtain ⟨hr,hqb,hf,hc⟩ := Round.fits_at hq hJ h
  have hb : 0 < (b:ℝ) := zero_lt_one.trans hf.one_lt
  have hX : 0 < Xval b (b^J) := mul_pos (pow_pos hf.m_pos _) (pow_pos hb _)
  have hb' : b ≤ b^J := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ J)
  exact Round.affine_window hq' hf w hw
    (fun p lo hi => (hw' p).trans (Round.weight_bound hb hX hf.log_bound ⟨lo,hi⟩)) hc
    (DilationGrid.count q (by omega) hb'
      (Nat.pow_le_pow_right (by omega) (by omega)) (hr.trans hb')) hH low

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
