module
public import RH.Bounds.Assembly.DemandPocket
public import RH.Geometry.Sharing.Lanes.PaperAmplified
public import RH.Bounds.PrimePowers.Balance.SectorColdCopy
public import RH.Certificates.Tables.BillSigns
public import RH.Bounds.Reading.CoverSector
public import RH.Bounds.Reading.ExactFinal
import all RH.Bounds.Reading.ExactFinal
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction PriceDescent Window Panel
open Unified.Observation
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}

open Certified.RationalRead

def pairedAt (Z : Kit K) (w : ℚ ≃+* K) (j : 𝓞 ℚ →+* K) (ρ : 𝓞 ℚ →+* ZMod p) :=
  let q : Nat.Primes := ⟨p,Fact.out⟩
  let v : ↥((unitJob {q}).task w).primes :=
    (unitJob {q}).lift w ⟨q,Finset.mem_singleton_self _⟩
  paired Z j ρ w v rfl

open Real Activation.Extraction.Lane

variable {L : Type} (r : Lane (𝓞 ℚ) L)
    (hs : r.s = finalSite)
    (hc : ∀ᶠ x : ℝ in atTop, ∃ (n : ℕ) (i : Fin r.used.length),
      1 / 100 * (x / (p : ℝ) ^ n) ≤ (r.used.get i).W (x / (p : ℝ) ^ n))

include hs hc in
lemma auxiliary_local (D : Paired Z j ρ G) {t : ℝ} (ht : 0 < t) :
    Costs G
      (fun (_:Unit) _ => ‖r.s‖ * log (Nat.card (Set.range (fun z : r.b.Z => ρ z))))
      (D.sheet.net ρ (⊥ : View Plane r.b.Z) r.catalyst (fun _ z => (z:𝓞 ℚ)) t)
      (roof r.S / t) := by
  let z : r.b.Z → 𝓞 ℚ := Subtype.val
  have hr : Reach p (1 / 100) r.catalyst (fun _ => ρ ∘ z) (ρ ∘ z) := by
    filter_upwards [hc] with s hc
    obtain ⟨n, k, hw⟩ := hc
    refine ⟨n, k, rfl, fun p hp => ?_⟩
    rw [catalyst, Tent.catalyst, Mask.profile_cap]
    simpa [hs, finalSite, real_inner_smul_left, hp] using hw
  have cap (i : r.Relevant) (p : Plane) : (r.catalyst i).profile p ≤ roof r.S := by
    rw [catalyst,Tent.catalyst,Mask.profile_cap]
    obtain ⟨u,_,hu⟩ := (r.checked i).1
    exact le_trans (inf_le_left (α := ℝ)) (by simpa [hu] using roof_site r.S u (p 0))

  let M := r.catalyst
  let x := fun _ : r.Relevant => z
  let V := ⊥ ⊔ View.copy finalSite (ρ ∘ z)
  have lower : Costs G (fun (_:Unit) _ =>
      ‖r.s‖ * log (Nat.card (Set.range (fun z : r.b.Z => ρ z))))
      (fun (_:Unit) => D.sheet.center V) 0 := by
    refine Costs.of_le fun _ => ⟨(),?_⟩
    filter_upwards [D.sheet.range_copy finalSite (ρ ∘ z)] with u h
    rw [hs,show V = _ from bot_sup_eq _,add_zero]
    exact h
  have step := D.sheet.add_copy (x:=x) ρ hr (by norm_num) (roof_pos r.S)
    cap r.catalyst_neg ⊥ ht
  have step₂ := ((lower.trans (D.sheet.fair ρ V M x ht)).trans step)
  simp only [zero_add,add_zero] at step₂
  exact step₂

lemma recover_one [Fintype L] (ρ : 𝓞 ℚ →+* ZMod p) (V : View Plane L)
    {t : ℝ} (c : ℝ) (ht : 0 < t)
    (pay : Costs (plus Z)
      (fun (_:Unit) _ => ‖r.s‖ * log (Nat.card (Set.range (fun z : r.b.Z => ρ z))))
      (auxiliaryRows j r t) c) :
    Costs (plus Z) (chargeRows j (V ⊔ View.copy r.s r.w) r.S t) (chargeRows j V r.S t)
      (r.b.recoveryCost ρ r.d r.s + c) := by
  have hj : Function.Injective j := by
    intro x y e
    obtain ⟨m,rfl⟩ := Rat.integerIndex.symm.surjective x
    obtain ⟨n,rfl⟩ := Rat.integerIndex.symm.surjective y
    change j (m : 𝓞 ℚ) = j (n : 𝓞 ℚ) at e
    rw [map_intCast,map_intCast] at e
    rw [Int.cast_injective (α:=K) e]
  have amp := r.amplified_paper Z j t V hj ht
  refine (Costs.recover (A:=chargeRows j (V ⊔ View.copy r.s r.w) r.S t) (B:=auxiliaryRows j r t)
    (C:=chargeRows j V r.S t) (c:=indexWidth r.d r.s * log r.b.C.card / r.b.B +
      ‖r.s‖ * log r.b.Z'.card) amp pay).mono ?_
  rw [Box.recoveryCost,mul_sub]
  exact le_of_eq (by ring)

/-- A single auxiliary comparison works at every output.  The copied
coordinates change, so the union bound still pays the fee n times. -/
lemma recover_all [Fintype L] {n : ℕ} [NeZero n] (ρ : 𝓞 ℚ →+* ZMod p)
    (V : View Plane L) (S : Sensors (𝓞 ℚ) L) (b : Box (𝓞 ℚ)) (z : Fin n → L → b.W)
    (d : ℝ) (used : List Tent)
    (valid : ∀ i k, S.Has (fun e => (z i e : 𝓞 ℚ)) (used.get k) ∧ (used.get k).Small d)
    {t : ℝ} (c : ℝ) (ht : 0 < t)
    (pay : Costs (plus Z)
      (fun (_:Unit) _ => ‖finalSite‖ * log (Nat.card (Set.range (fun x : b.Z => ρ x))))
      (auxiliaryRows j (L:=L) ⟨S,b,z 0,finalSite,d,used,valid 0⟩ t) c) :
    Costs (plus Z) (chargeRows j (V ⊔ View.join (fun i => View.copy finalSite (z i))) S t)
      (chargeRows j V S t) (n * (b.recoveryCost ρ d finalSite + c)) := by
  have all := Costs.union_cost (G:=plus Z) (J:=fun W => (data j W S.masks S.z t).LiveTest)
    (fun W => chargeRows j W S t) V (fun i => View.copy finalSite (z i))
    (fun _ => b.recoveryCost ρ d finalSite + c) (fun W _ i =>
      recover_one (L:=L) ⟨S,b,z i,finalSite,d,used,valid i⟩ ρ W c ht pay)
  rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at all

variable {L : Type} [Fintype L] [Nonempty L] {t : ℝ} {Q : DigitPrime ℚ}

lemma collect (J : Ice G (ZMod Q.q)) (V : View Plane L)
    {ι : Type} [Fintype ι] (lows : ι → Low Q L) (S : Sensors (𝓞 ℚ) L)
    (hc : ∀ i, S.Covers (lows i).x Q.q (lows i).v) (ht : 0 < t)
    {F : Ω → ℝ} (lo : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in G, F u ≤ J.center (V.withLows lows) u + ε) :
    Costs G (fun (_:Unit) => F) (J.net Q.res V S.masks S.z t)
      (Fintype.card ι * (roof S / t)) := by
  let fam := fun i => View.copy (lows i).dest (lows i).res
  have step (W : View Plane L) (i : ι) :
      Costs G (J.net Q.res (W ⊔ fam i) S.masks S.z t) (J.net Q.res W S.masks S.z t) (roof S / t) := by
    have hr : Reach Q.q (lows i).v S.masks (fun k => Q.res ∘ S.z k) (lows i).res := by
      filter_upwards [hc i] with s hs
      obtain ⟨n, u, ⟨k, hk, rfl⟩, hw⟩ := hs
      refine ⟨n, k, congrArg (Q.res ∘ ·) hk, fun p hp => ?_⟩
      simpa [Sensors.masks, hp] using hw
    exact J.add_copy Q.res hr (lows i).v_pos (roof_pos S)
      (fun k p => by simpa [Sensors.masks] using roof_site S k (p 0)) S.neg W ht
  have all := Costs.union_cost (G:=G)
    (J:=fun W => (Ice.listFor Q.res W S.masks S.z t).LiveTest)
    (fun W => J.net Q.res W S.masks S.z t) V fam (fun _ => roof S / t) (fun W _ => step W)
  have low : Costs G (fun (_:Unit) => F) (fun (_:Unit) => J.center (V.withLows lows)) 0 := by
    intro _ ε he
    refine ⟨{()},?_⟩
    filter_upwards [lo _ he] with u h
    exact ⟨(),Finset.mem_singleton_self _,by simpa only [add_zero] using h⟩
  have e := (low.trans (J.fair Q.res (V.withLows lows) S.masks S.z ht)).trans all
  rwa [zero_add,zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
