module
public import RH.Bounds.PrimePowers.High.RoofPhases
public import RH.Bounds.Assembly.DemandAmplify
public import RH.Bounds.Assembly.DemandPressure
public import RH.Digits.Comparison.ComparisonOn
import all RH.Bounds.PrimePowers.High.Schedule
import all RH.Bounds.PrimePowers.High.Tents
import RH.Digits.Arithmetic.Basic
import RH.Prices.Rules.Defs
import RH.Prices.Views.Expansion
import RH.Prices.Rules.Basic
public import RH.Bounds.PrimePowers.Low.SectorStart
public import RH.Bounds.PrimePowers.Balance.SectorCenter
import all RH.Bounds.PrimePowers.Low.GridSensor
import all RH.Bounds.PrimePowers.High.Bridge
import all RH.Bounds.PrimePowers.High.Seed
import RH.Bounds.PrimePowers.High.Install

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Filter Topology Real NumberField Primes Unified.Observation
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
variable {L : Type} (S : Sensors (𝓞 ℚ) L)
    {q : ℕ} {P : ScaleParams} {n : ℕ} (z : Fin n → L → 𝓞 ℚ)

/-- The third stage alone covers the required period at the auxiliary
prime. All outputs therefore use the very same ordered list. -/
def History.Roots.auxiliary (r : History.Roots) (rad : Radius) : List Tent :=
  r.values.map (fun u => shape rad ⟨.third, History.center r.k u⟩)

theorem schedule_for_every_pick
    {A : ℕ} (hA : 0 < A) (hc : P.c = 1 / (2*A))
    (s : Scale q P) (hm : 8000*A ≤ s.m)
    (DH : Finset (ℚ × ℚ))
    (hH : s.H.intervals = DH.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    (ell : ℕ) (hell : 1 < ell) (hlog : log ell ≤ 2 * (s.m : ℝ) ^ 2)
    (d : ℕ) (pick : History.Select) :
    let book := History.clusters q s.b s.m ell (slots A s.m ell) A d pick DH
    let T := install (shape (radius P)) z S book.hist
    let used := book.last.auxiliary (radius P)
    125 * |bound (radius P)| ≤ (s.m:ℝ) ∧ book.good ∧
    (∀ ⦃w y⦄, S.Has w y → T.Has w y) ∧
    (∀ j i, T.Has (z j) (used.get i) ∧ (used.get i).Small (bound (radius P))) ∧
    ∀ᶠ x : ℝ in atTop, ∃ (m : ℕ) (i : Fin used.length),
      1/100 * (x/(ell:ℝ)^m) ≤ (used.get i).W (x/(ell:ℝ)^m) := by
  have size : min (1/4) (P.c/4) = 1 / (8*A) := by
    have h : P.c ≤ 1 := by
      rw [hc,div_le_iff₀ (by positivity)]
      linarith [(show 1 ≤ (A:ℝ) by exact_mod_cast hA)]
    rw [min_eq_right (show P.c/4 ≤ (1:ℝ)/4 by linarith),hc]
    field_simp
    ring
  have bound_eq : ((64*A:ℚ):ℝ) = bound (radius P) := by
    change _ = 2 * (4 / min (1 / 4) (P.c / 4))
    rw [size]
    push_cast
    field_simp
    ring
  have hd : 125 * |bound (radius P)| ≤ (s.m : ℝ) := by
    rw [← bound_eq,abs_of_nonneg (by positivity)]
    exact_mod_cast (show 125*(64*A) ≤ s.m by omega)
  have rad : (radius P).inner = 1 / (8000*A) := by
    change min (1/4) (P.c/4) / 1000 = _
    rw [size]
    field_simp
    ring
  have hslots : 1 ≤ ((4000*A:ℕ):ℝ) * (2*(radius P).inner) := by
    rw [rad]
    push_cast
    field_simp
    linarith
  have hsize : 1 ≤ (radius P).inner * s.m := by
    rw [rad,one_div,inv_mul_eq_div,one_le_div (by positivity)]
    exact_mod_cast hm
  have mesh := slots_mesh _ _ _ hslots hell hsize hlog
  have hn : 0 < slots A s.m ell := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.cast_zero,mul_zero] at mesh
    exact (log_pos (by exact_mod_cast hell : (1:ℝ)<ell)).not_ge mesh
  let book := History.clusters q s.b s.m ell (slots A s.m ell) A d pick DH
  have good : book.good := by
    exact ⟨(seed_keys s DH hH).1,History.later_positive q s.b s.m A d pick DH hell hn⟩
  have covers : ∀ x : ℝ, 1 ≤ x → ∃ m : ℕ, ∃ u ∈ book.last.values,
      x / (ell:ℝ)^m ∈ (Batch.mk .third (History.center book.last.k u)).core (radius P) := by
    unfold book History.clusters
    dsimp only
    exact History.Round.covers_period _ _ _ hell mesh
  let used := book.last.auxiliary (radius P)
  refine ⟨hd,good,fun _ _ => install_has_old _ _ _,?_,?_⟩
  · intro j i
    obtain ⟨u,hu,e⟩ := List.mem_map.mp (List.get_mem used i)
    rw [← e]
    refine ⟨install_has _ _ _ _ ?_,shape_small _ _⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_append_left _ (List.mem_map_of_mem (l:=book.last.values)
      (f:=fun w => [(⟨.third, History.center book.last.k w⟩:Batch)]) hu),List.mem_singleton_self _⟩
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    obtain ⟨m,u,hu,hit⟩ := covers x hx
    have mem : shape (radius P) ⟨.third, History.center book.last.k u⟩ ∈ used :=
      List.mem_map_of_mem (f:=fun w => shape (radius P) ⟨.third, History.center book.last.k w⟩) hu
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    exact ⟨m,i,by rw [hi]; exact shape_high_core hit⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation Thermal.Witness

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)

/-- The high estimate is requested on the very resolution used to
print the low rows. Its proof is supplied only after the low search. -/
def Activation.High.RowEstimate [IntegralChart ℚ] : Prop :=
  ∀ (Q : DigitPrime ℚ) (sa : ScaleParams) {A : ℕ} (C a W₀ : ℕ),
    0 < A → sa.c = 1/(2*A) →
    ((1/(16000*A):ℚ):ℝ) = (High.radius sa).inner / 2 →
    (a:ℝ)*Q.c + Q.C ≤ W₀ →
    ∀ s : Scale Q.q sa, High.baseCut A sa.J ≤ s.b →
    High.expCut A (Module.finrank ℚ ℚ) W₀ ≤ s.u →
    ∀ (p : Nat.Primes) (DH : Finset (ℚ × ℚ)),
    s.H.intervals = DH.image (fun p => ((p.1:ℝ),(p.2:ℝ))) →
    ∀ pick, High.GridJoint s (Module.finrank ℚ ℚ) (High.slots A s.m p.val) (log p.val) pick →
    BandExcess s.b s.m Q.q s.H s.core (Module.finrank ℚ ℚ) dLog →
    ∀ {n : ℕ} [NeZero n] {E ι : Type} [Fintype E] [Nonempty E] [Fintype ι]
      (V : View Plane E) (lows : ι → Low Q E) (y : Fin n → E → 𝓞 ℚ),
    AdmissibleOn Q s C a V lows y →
    ∀ r : LowSensors.Resolution, r.η = 1/((s.b:ℝ)*(s.b^(sa.J*C))^3) →
    r.Tuned (log Q.q) ((s.m:ℝ)^C) s.b →
    let book := High.History.clusters Q.q s.b s.m p.val (High.slots A s.m p.val)
      A (Module.finrank ℚ ℚ) pick DH
    let T := High.install (High.shape (High.radius sa)) y (r.sensors lows) book.hist
    ∀ᶠ k : ℕ in atTop, Costs (plus Z) (chargeRows (ints i) V T k)
      (fun (_:Unit) x => x.H (centerRaw K V).obj) ((3*n+1) + (charge lows+n))

theorem Activation.High.row_estimate [PrimeBase K] [IntegralChart ℚ] : High.RowEstimate Z i := by
  intro Q sa A C a W₀ hA hc ht hW s hb hu p DH hH pick joint excess
    n nn E ι fE nE fI V lows y adm r step tuned
  let W := (a:ℝ) * Q.c + Q.C
  have h0 : 0 ≤ High.height s (Module.finrank ℚ ℚ) W :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le) Q.C_pos.le)
  obtain ⟨base,shared,cert⟩ :=
    LowSensors.start_program Z i Q sa C s r step tuned V adm.low adm.tag
  let S := r.sensors lows
  have hz (j : Fin n) (e : E) :
      WidthLE (y j e) (High.height s (Module.finrank ℚ ℚ) W) := by
    change WidthLE _ (s.m * Q.c + ((a:ℝ) * Q.c + Q.C))
    rw [← add_assoc, ← add_mul]
    exact adm.height j e
  have tags : High.JointWidth s V S y (High.lowWidth s.b s.m C) := cert
  have hi :=
    High.scheduled_point Z i V S y
      W Q.prime_q.one_lt hA hc hW s hb hu
      DH hH excess p.val p.property.one_lt pick joint h0 ht hz shared tags
  have cast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [cast.eventually (eventually_gt_atTop (0:ℝ)),
    cast.eventually hi] with k pos up
  exact up.trans (base k pos)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
