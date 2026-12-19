module
public import RH.Bounds.PrimePowers.Schedule.SectorFees
public import RH.Bounds.PrimePowers.Low.Expense
import all RH.Bounds.PrimePowers.Low.Expense
import RH.Geometry.Integration.Quote

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open NumberField Activation Graded
variable (Z : Kit K)
variable {L : Type} [Fintype L]
variable (i : ℚ →+* K) {s : Finset Nat.Primes}
variable (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open Sensors

lemma by_signal (T : Sensors (𝓞 ℚ) L)
    {ι : Type} [Fintype ι] (x : ι → L → 𝓞 ℚ) (slot : S.I → ι) (same : ∀ j, x (slot j) = S.z j)
    (F : S.I → PL) (read : ∀ j, (T.bose V).Read (Signal.C (S.z j)) (F j))
    (cost : ι → ℝ)
    (account : ∀ i, ∃ g : Plane → ℝ, (∀ X, 0 ≤ g X) ∧ ArcCost.Allowance g (cost i) ∧
      ∀ j, slot j = i → ∀ X : Plane, (S.tent j).W (X 0) ≤ F j X + g X)
    {t : ℝ} (ht : 0 < t) :
    Costs (plus Z) (point i V S t) (point i V T t) (∑ a, cost a) := by
  let group (i : ι) := Option {j // slot j = i}
  let old (i : ι) : group i → PL := fun q => q.elim 0 fun j => F j.val
  let G (i : ι) := finSup (old i)
  let more (i : ι) : group i → PL :=
    fun q => q.elim (PL.const (-1)) fun j => (S.masks j.val).profile
  let D (i : ι) := finSup (more i)
  have gap (i) : D i 0 < G i 0 := by
    refine lt_of_lt_of_le ?_ (le_finSup (old i) none 0)
    rw [show D i = finSup (more i) from rfl,PL.finSup_apply,finSup_lt_iff]
    rintro (_ | j)
    · exact neg_one_lt_zero
    exact S.neg j.val
  have paid (i) : quote t (D i - G i)⁺ ≤ cost i := by
    obtain ⟨g,hn,hi,hg⟩ := account i
    refine ArcCost.radial_excess ht hi hn (gap i) ?_
    intro X
    rw [show D i = finSup (more i) from rfl,PL.finSup_apply]
    apply finSup_le
    rintro (_ | ⟨j,hj⟩)
    · exact neg_one_lt_zero.le.trans ((le_finSup (old i) none X).trans
        (le_add_of_nonneg_right (hn X)))
    · have le : F j ≤ G i := le_finSup (old i) (some ⟨j,hj⟩)
      exact ((S.tent j).mask_profile X).le.trans
        ((hg j hj X).trans (add_le_add_left (le X) _))
  have hr (i : ι) : (T.bose V).Read (Signal.C (x i)) (G i) := by
    refine Bose.Read.finSup (f:=old i) ?_
    rintro (_ | ⟨k,hk⟩)
    · rw [show old i none = 0 from rfl,← Pair.pl_zero]
      exact .tap (.center _)
    · change (T.bose V).Read (Signal.C (x i)) (F k)
      rw [← hk,same]
      exact read k
  exact (cold_complete Z i V S T x G D gap hr
    (fun j => ⟨slot j,same j,le_finSup (more (slot j)) (some ⟨j,rfl⟩)⟩) ht).mono
    (Finset.sum_le_sum fun a _ => paid a)

/-- Lower the sensors of the first component while keeping an arbitrary
additional finite system. The allowance includes recovery of the dummy. -/
def Shared (U : ℝ) : Prop :=
  ∃ h R d : S.I → ℝ, (∀ j, 0 ≤ h j) ∧ (∀ j, 0 ≤ R j) ∧
    (∀ j l, WidthLE (S.z j l) (h j)) ∧ (∀ j, (S.tent j).ValidCut (d j)) ∧
    ∀ (T : Sensors (𝓞 ℚ) L) (a : ℝ), 0 ≤ a → ∀ t > 0,
      Costs (plus Z) (point i V (S ++ T) t)
        (point i V (S.lower (fun j => a * (h j + R j)) ++ T) t)
        (a * (U - 4 * ∑ j, exp (-R j) / d j))

open LowSensors LowSensors.Resolution

section
variable {Q : DigitPrime ℚ} {ι : Type} [Fintype ι]
variable {r : Resolution} {b B M : ℝ} {n : ℕ}
variable {lows : ι → Low Q L}
variable (ht : r.Tuned (log Q.q) B b) (hok : LowOK V n lows M B)

include ht hok

lemma install_three_quarters :
    ∀ t > 0, Costs (plus Z) (point i V (r.sensors lows) t) (point i V empty t)
      (OAI.NumberTheory.ExtendedRiemannHypothesis.charge lows + 3 / 4 * n) := by
  intro t ht'
  refine (by_signal Z i V (r.sensors lows) .empty (fun i => (lows i).x)
    (fun j => j.1) (fun j => rfl) (fun j => (lows j.1).cell.support)
    (fun j => read_support hok _ j.1) (fun i => (lows i).charge + 3/4 * (1/B)) ?_ ht').mono ?_
  · intro i
    obtain ⟨g,hn,hi,hg⟩ := r.install_band (lows i) ht (hok.card_S_le i) (hok.v_le i)
    refine ⟨g,hn,hi,?_⟩
    rintro ⟨j,k⟩ rfl
    exact hg k
  · rw [Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (error ht hok) (by norm_num)) _

/-- The low sensors are charged for archimedean expenses with any allowance
at least n times (b² / 2 times the budget + 1). -/
lemma shift_shared {U : ℝ} (hU : b ^ 2 / 2 * (n * M) + n ≤ U) :
    Shared Z i V (r.sensors lows) U := by
  have hb : 0 ≤ b := by linarith only [ht.large]
  refine ⟨fun j => (lows j.1).h, fun _ => 3 * b, fun j => (lows j.1).s / 2,
    fun j => (lows j.1).h_nonneg, fun _ => by positivity, fun j => (lows j.1).width,
    fun j => r.low_validCut (lows j.1) j.2, ?_⟩
  intro T α hα t ht'
  let W (i : ι) (j : r.Index (lows i).S) := r.tent (lows i).v_pos j
  let F (i : ι) (j : r.Index (lows i).S) := (lows i).cell.support ⊔
    ((W i j).lower (α * ((lows i).h + 3 * b))).mask.profile
  let S := (r.sensors lows).lower (fun j => α * ((lows j.1).h + 3 * b))
  let fees (i : ι) := α * (b ^ 2 / 2) * (lows i).budget
  refine (by_signal Z i V (r.sensors lows ++ T) (S ++ T)
    (Sum.elim (fun i => (lows i).x) T.z)
    (Sum.elim (fun j => .inl j.1) Sum.inr) (by rintro (_|_) <;> rfl)
    (Sum.elim (fun j => F j.1 j.2) (fun j => (T.tent j).mask.profile))
    ?_ (Sum.elim fees (fun _ => 0)) ?_ ht').mono ?_
  · rintro (j | j)
    · exact (read_support hok _ j.1).sup (Sensors.Has.read V ((S.has j).inl T))
    · exact Sensors.Has.read V ((T.has j).inr S)
  · rintro (i|i)
    · obtain ⟨g,hn,hi,hg⟩ := r.lower_band (lows i) ht (hok.card_S_le i) hα
      refine ⟨g,hn,hi,?_⟩
      rintro (⟨k,j⟩ | j) h
      · cases h
        intro X
        change (W k j).W (X 0) ≤ F k j X + g X
        simpa only [F,W,PL.sup_apply,Tent.mask_profile] using hg j X
      · cases h
    · refine ⟨fun _ => 0,fun _ => le_rfl,ArcCost.Allowance.zero,?_⟩
      rintro (j|j) h
      · cases h
      · intro X
        exact ((T.tent j).mask_profile X).ge.trans_eq (add_zero _).symm
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero,fees]
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ?_) hα
    exact (add_le_add (mul_le_mul_of_nonneg_left hok.budget (by positivity))
      (entropy_sum ht hok)).trans hU

end

end Certified.RationalRead.LocalBound.FiniteDemand
end
