module
public import Mathlib.Data.Nat.Find
public import RH.Geometry.Sharing.Lanes.PaperDemand
public import RH.Prices.Program.H17Levels

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter HeightCount GridApprox Book Schedule Tensor.Tropical.Units
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows

namespace Plan
variable {K : Subfield ℂ} [NumberField K]

variable [PrimeBase K]

def near (x : Leaf K) (v : x.s) (k : ℕ) (U : Candidate x) :=
  ∀ y, v.val.abv ((tpow x.T x.power - U) y) < (2:ℝ)^((1:ℤ)-k)

/-- Only one height comparison per tuple is needed. Each admissible
correction is tested at its own largest depth before prices are read. -/
def depthOf (x : Leaf K) (v : x.s) (U : Candidate x) :=
  Nat.findGreatest (fun k => near x v k U) x.limit

abbrev admissible (x : Leaf K) (v : x.s) (C : Finset (Candidate x)) :=
  C.filter (near x v 0)

def wall (x : Leaf K) (c : x.s → Finset (Candidate x)) (p : Obj K Plane → ℝ) :=
  ∀ u : (∀ v, ↥(admissible x v (c v))), (∀ v, cheapAt x p (u v).val) →
    (∑ v, depthOf x v (u v).val) < x.limit

omit [PrimeBase K] in
lemma near_zero (x : Leaf K) (v : x.s) : near x v 0 0 := by
  intro y
  rw [sub_zero]
  simpa using ((IntegerEntry.power x.z x.integer y).bounded v.val.isNonarchimedean).trans_lt
    (by norm_num : (1:ℝ) < 2)

def byOffers {T : Obj K Plane} (t : Card (ShortFit.allowedKit K) T) (nz : T ≠ 0)
    (Y : Raw K Plane) (x : Leaf K) (c : x.s → Finset (Candidate x))
    (out : T = factor x * Y.obj) :
    Plan fun p => p T ≤ t.value + 1/64 → wall x c p := by
  let a := all fun u : (∀ v, ↥(admissible x v (c v))) =>
    height t nz Y x out (fun v => depthOf x v (u v).val)
      (fun _ => Nat.findGreatest_le _)
      (fun v => (u v).val) (fun v => Nat.findGreatest_spec
        (P:=fun k => near x v k (u v).val) (Nat.zero_le x.limit)
        (show near x v 0 (u v).val from (Finset.mem_filter.mp (u v).property).2))
  exact a.thenDo fun _ h low u cheap => h u low cheap

open OneTarget FinitePrice in
theorem paper_wall (x : Leaf K) (c : x.s → Finset (Candidate x)) :
    ∀ᶠ p in Watch.paper (ShortFit.allowedKit K), wall x c p := by
  refine ⟨{factor x},1/64,by norm_num,fun T nz dvd => ?_⟩
  have part : factor x ∣ T := by
    simpa only [Check.liveFactor,ite_eq_right (live_factor x)] using
      dvd (factor x) (Finset.mem_singleton_self _)
  obtain ⟨u,eu⟩ := part
  obtain ⟨Y,rfl⟩ := u.exists_rep
  intro t
  let a := byOffers t nz Y x c eu
  refine ⟨a.places,fun d sub r => ?_⟩
  filter_upwards [a.along d sub r] with j h
  obtain ⟨p,eq,valid⟩ := h
  change readAt d r j T ≤ t.value+1/64 → wall x c (readAt d r j)
  rw [←eq]
  exact valid

open Real

omit [PrimeBase K] in
lemma log_bound (x : Leaf K) {k : x.s → ℕ} (hm : 0 < Charges.mass x.z)
    (good : (∑ v, k v) < x.limit) :
    (∑ v : x.s, (k v:ℝ)) * log 2 ≤
      (x.power:ℝ)*(log (Charges.mass x.z)/2 + 1/(x.J:ℝ)) := by
  let m := Charges.mass x.z
  let a := archBits m x.power
  have h : 4^a ≤ m^x.power := Nat.pow_log_le_self 4 (pow_ne_zero _ hm.ne')
  have le : (4:ℝ)^a ≤ (m:ℝ)^x.power := by exact_mod_cast h
  have arch := log_le_log (by positivity) le
  rw [log_pow, log_pow,show (4:ℝ)=2^2 by norm_num,log_pow] at arch
  have paid : (a:ℝ)*log 2 ≤ (x.power:ℝ)*(log m/2) := by
    norm_num at arch
    linarith only [arch]
  have div : (↑(x.power/x.J):ℝ) ≤ (x.power:ℝ)*(1/x.J) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (Nat.cast_pos.mpr x.positive)]
    exact_mod_cast Nat.div_mul_le_self _ _
  apply le_trans (mul_le_mul_of_nonneg_right (show (∑ v, (k v:ℝ)) ≤ (a:ℝ)+(↑(x.power/x.J):ℝ)
    by exact_mod_cast good.le) HeightCount.log_pos.le)
  rw [add_mul,mul_add]
  exact add_le_add paid ((mul_le_of_le_one_right (by positivity) HeightCount.log_upper).trans div)

end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows
end
