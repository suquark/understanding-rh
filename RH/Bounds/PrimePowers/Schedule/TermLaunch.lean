-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Schedule.TermPrepare

/-! The same family of primes and the same positive scale suffice for
the short tests alone and for the tests with both groups.  The comparison
covers the original tents and retains their old reference sums exactly. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open Activation Graded Gain Primes Thermal.Witness
open Disk.Binary Disk.Binary.Sensor RampTicket
open RampBand (seed seed_pos)
open BinaryUpper (batch)
namespace RampGeo
open Split
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    {J t n H : ℕ} {outer core B : Band} {ρ : ℝ} {y : Fin n → L → 𝓞 ℚ}

set_option maxHeartbeats 1800000 in
theorem launch (initial : Initial J t outer core B) (hj : 100000 ≤ J)
    (sz : BinaryExchange.Bounds J t extra)
    (src : BinaryExchange.Supply (m J t) core V S y ρ) (step : Step J t core B H)
    (radius : ρ ≤ Real.log (RampTicket.readRatio B))
    (hw : ∀ j l, WidthLE (y j l) ((↑(m J t+extra:ℕ):ℝ)*log 2))
    (space : 8 * log (m J t) + exp (-(8 * log (m J t))) + 16 ≤ 16 * log (m J t) + 1) :
    let w := m J t + extra
    let h := (w:ℝ)*log 2
    let R := 8*log (m J t)
    let g₁ := h+R+exp (-R)+16
    let g₂ := h+15+exp (-15)+16
    let A := batch y (first (B:=B))
    let C := stage J t y src.1 w H
    ∃ (D : Finset Nat.Primes) (M u : ℝ) (T U : Sensors (𝓞 ℚ) L)
        (d₁ : T.I → ℝ) (d₂ : U.I → ℝ),
      D.Nonempty ∧ M = D.card ∧ 0 < u ∧
      (∑ j, exp (-R) / d₁ j) = (∑ j : A.I, exp (-R) / lo j.1) ∧
      (∑ j, exp (-15) / d₂ j) = (∑ _ : C.I, exp (-15) / (seed H/4)) ∧
      (∀ j l, WidthLE (T.z j l) h) ∧ (∀ j l, WidthLE (U.z j l) h) ∧
      (∀ j, 0 < d₁ j ∧ (T.tent j).f (d₁ j) ≤ (T.tent j).g (d₁ j)) ∧
      (∀ j, 0 < d₂ j ∧ (U.tent j).f (d₂ j) ≤ (U.tent j).g (d₂ j)) ∧
      (∀ j x, x ≤ d₁ j → (T.tent j).g x = (T.tent j).row x) ∧
      (∀ j x, x ≤ d₂ j → (U.tent j).g x = (U.tent j).row x) ∧
      (∀ j x, (T.tent j).W x ≤ u*g₁ + (b t:ℝ)/X J t) ∧
      (∀ j x, (U.tent j).W x ≤ u*g₂ + seed H/2) ∧
      (∀ z : ℝ, 0 < z → Costs (plus Z) (point i V (S ++ (A ++ C)) z)
        (point i V (S ++ (T ++ U).lower (Sum.elim (fun _ => u*g₁) (fun _ => u*g₂))) z) 0) ∧
      ∀ a : ℚ, 0 < a → ∀ᶠ z : ℝ in atTop,
        Scoreable Z i V (S ++ T) D M (u*M) z a
          (point i V (S ++ T.lower (fun _ => u*g₁)) z) ∧
        Scoreable Z i V (S ++ (T ++ U)) D M (u*M) z a
          (point i V (S ++ (T ++ U).lower (Sum.elim (fun _ => u*g₁) (fun _ => u*g₂))) z) := by
  intro w h R g₁ g₂ A C
  obtain ⟨l,r,D,P,Q,peakA,peakC,cp,cq,tagA,tagBoth⟩ := paired initial hj sz src step radius
  have hh : 0 ≤ h := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have hr : 0 < R := mul_pos (by norm_num) (zero_lt_one.trans_le sz.log_large)
  have hg : 0 < g₁ := by unfold g₁; positivity
  have hf : 0 < g₂ := by unfold g₂; positivity
  have le₁ : g₁ ≤ h + (16*log (m J t)+1) := by unfold g₁ R; linarith only [space]
  have le₂ : g₂ ≤ h + 32 := by
    unfold g₂
    linarith only [exp_le_one_iff.mpr (by norm_num : -(15:ℝ) ≤ 0)]
  have cert₁ (j : A.I) : (P j).Certified D g₁ :=
    ⟨fun k => le₁.trans ((cp j).1 k), (cp j).2⟩
  have cert₂ : Q.Certified D g₂ := ⟨fun k => le₂.trans (cq.1 k),cq.2⟩
  have hd : D.Nonempty := by
    obtain ⟨p,hp⟩ := Finset.nonempty_of_sum_ne_zero (hf.trans_le (cert₂.1 0)).ne'
    exact ⟨p,cert₂.2 p 0 hp⟩
  have one : 1 ≤ (D.card:ℝ) := by exact_mod_cast (show 1 ≤ D.card from Finset.card_pos.mpr hd)
  have hx : 0 < (b t:ℝ)/X J t :=
    div_pos (by exact_mod_cast b_pos t) (by exact_mod_cast X_pos J t)
  have hy := half_pos (seed_pos H)
  let p₁ := fun j : A.I => create hx (first_window initial j.1) (P j) (peakA j)
  let p₂ := fun j : C.I => create hy (window J t src.1 w H) Q (peakC j)
  obtain ⟨u,φ₁,φ₂,hu,rise₁,rise₂,row₁,row₂,top₁,top₂,final⟩ :=
    prepare_both Z i V S A C (P:=P) (Q:=fun _ => Q) p₁ p₂ D rfl one hg hf hx hy
      (fun j => first_window initial j.1) (fun _ => window J t src.1 w H)
      (fun _ => (inferInstance : IsEmpty Empty)) (fun _ => (inferInstance : IsEmpty Empty))
      (fun j => lo j.1) (fun _ => seed H/4)
      (fun j => ⟨(first_window initial j.1).pos,(first_window initial j.1).f_lt.le⟩)
      (fun _ => quarter J t src.1 w H) cert₁ (fun _ => cert₂) tagA tagBoth
  exact ⟨D,D.card,u,group p₁ φ₁,group p₂ φ₂,(fun j => lo j.1),(fun _ => seed H/4),
    hd,rfl,hu,rfl,rfl,(fun j => hw j.2),hw,rise₁,rise₂,row₁,row₂,top₁,top₂,final⟩

end RampGeo
end
