module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Family.SectorFamilyFee
public import RH.Coefficients.Sectors.Comparison
import all RH.Coefficients.Sectors.Comparison
import RH.Coefficients.Sectors.Count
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

/-- An explicit block size. Only the number of allowed displacements
and their multiplicity limit are needed. -/
lemma square_count (n k D B : ℕ) (hn : 0 < n) :
    let q := 4 * D * k * (B+1) + 1
    let N := (q*q)*n
    ((N*B+1)^D)^k ≤ 2^N := by
  intro q N
  let c := q * n * (B+1)
  have hq : 0 < q := Nat.succ_pos _
  have h1 : N * B + 1 ≤ N * (B+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have : 0 < N := by unfold N; positivity
    omega
  have sq : N * (B+1) ≤ c^2 := by
    unfold N c
    rw [show q*n*(B+1)=q*(n*(B+1)) by ring, mul_pow,
      show (q*q)*n*(B+1) = q^2*(n*(B+1)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have e : c ≤ 2^c := Nat.lt_two_pow_self.le
  have t : 2*D*k*c ≤ N := by
    rw [show 2*D*k*c = 2*D*k*(B+1)*(q*n) by unfold c; ring,
      show N = q*(q*n) by unfold N;ring]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 2 ≤ 4 by decide)))).trans (Nat.le_succ _))
  refine le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    ((h1.trans sq).trans (Nat.pow_le_pow_left e _)) _) _) ?_
  rw [←pow_mul,←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using t)

include hv in
theorem by_checks
    (cert : ∀ n, 0 < n → ∀ e, b.sector n e ≠ 0 → ∀ k, 0 < k →
      ∃ m, 0 < m ∧ ∃ t : Finset (Deg X I), t.Nonempty ∧ t.card ^ k ≤ 2 ^ (m*n) ∧
        T.output m n e = ∑ d ∈ t, T.piece m n e d) :
    r.graded b ≤ r.graded a + value G η := by
  apply Panel.toCosts.mpr
  intro x ε he
  obtain ⟨S,hs,sub⟩ := T.sites
  let c := r.width S * log 2 + 1
  let k := ⌈2*c/ε⌉₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  have pay : 2*c ≤ k*ε := by
    rw [←div_le_iff₀ he]
    exact (Nat.le_ceil _).trans (by unfold k; gcongr;omega)
  obtain ⟨m,hm,t,ht,size,eq⟩ := cert _ x.property.1 x.val.2 x.property.2 k hk
  exact r.pay_block hv T hs x hm (sub m _ _) t ht eq (binary_tax size he pay)

include hv in
theorem by_tables
    (all : ∀ e, ∃ D S B, T.Changes e D S B) :
    r.graded b ≤ r.graded a + value G η := by
  refine r.by_checks hv T fun n hn e live k _ => ?_
  obtain ⟨D,S,B,hc⟩ := all e
  let q := 4 * S.card * k * (B+1) + 1
  let m := q*q
  refine ⟨m,by unfold m q;positivity,_,totals_nonempty S B (m*n) (m • D e),
    (Nat.pow_le_pow_left (totals_card ..) _).trans (square_count n k S.card B hn),
    T.output_eq_sum live _ (fun _ => T.live_total hc)⟩

include hv T in
theorem graded_transform :
    r.graded b ≤ r.graded a + value G η := by
  refine r.by_tables hv T fun e => ?_
  have hs := Set.finite_iUnion fun l : L =>
    Set.finite_iUnion fun k : Set.Iic e =>
    Set.finite_iUnion fun j : Set.range T.g => T.hfin l k j
  refine ⟨0, hs.toFinset, 1, ?_⟩
  intro l d k j hk h
  have hd : d ∈ hs.toFinset := hs.mem_toFinset.mpr (Set.mem_iUnion.mpr
    ⟨l, Set.mem_iUnion.mpr ⟨⟨k,hk⟩, Set.mem_iUnion.mpr ⟨j,h⟩⟩⟩)
  exact ⟨⟨d,hd⟩, 1, le_rfl, by simp⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
