import Tests.Support.Tent
import RH.Bounds.PrimePowers.Sector.SectorLow
import RH.Prices.Places.Sensors.SectorProfile
import RH.Bounds.PrimePowers.Readout.SingleIncome
import RH.Bounds.PrimePowers.Schedule.BinomialTerminal
import RH.Bounds.PrimePowers.Schedule.RampMassCut
import RH.Bounds.PrimePowers.Sensors.RampBandBase

/-! Raise the intercepts of actual auxiliary sensors on the original
labels.  One signal pays once for the maximum of its reads.  The change
of the reference is charged separately for each sensor. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField Real
open Certified.RationalRead.LocalBound.FiniteDemand
open Activation Thermal.Witness
open scoped Classical
namespace RampTerminal

structure Room (a : Tent) (c r p : ℝ) : Prop where
  cut : 0 < c
  hr : 0 ≤ r
  hp : 0 ≤ p
  head : a.f c + (r+p) < 0
  good : 0 ≤ a.g c
  empty : IsEmpty a.J

namespace Room
variable {a : Tent} {c r p : ℝ}

def up (h : Room a c r p) : Tent where
  I := a.I
  J := a.J
  head j := (a.head j).lower (-(r+p))
  row := a.row.lower (-r)
  side j := (a.side j).lower (-r)
  head_pos := a.head_pos
  row_neg := a.row_neg
  side_neg := a.side_neg
  head_neg j := by
    have e := (a.head_le 0 j).trans (a.f_mono h.cut.le)
    rw [Line.apply_zero] at e
    change (a.head j).b - -(r+p) < 0
    linarith only [e,h.head]
  head_lt j := by
    have e := (a.head_le 0 j).trans (a.f_mono h.cut.le)
    have l := h.good.trans (a.g_anti h.cut.le)
    rw [Line.apply_zero] at e
    rw [a.g_zero] at l
    change (a.head j).b - -(r+p) < a.row.b - -r
    linarith only [e,h.head,l,h.hr]
  side_lt j := (h.empty.false j).elim

variable (h : Room a c r p)

lemma recover : h.up.damp r p 0 = a := by
  simp only [Tent.damp, up, Line.lower, max_eq_left h.hr, max_eq_left h.hp,
    sub_neg_eq_add,add_sub_cancel_right,max_self,add_zero]

lemma down {h : Room a c r 0} : h.up.lower r = a := by
  simp [Tent.lower,up,Line.lower,max_eq_left h.hr]

lemma head_le (x : ℝ) : h.up.f x ≤ a.f x + (r+p) := by
  rw [Tent.f_le]
  intro j
  rw [show h.up.head j = (a.head j).lower (-(r+p)) from rfl,Line.lower_apply,
    sub_neg_eq_add]
  exact add_le_add_left (a.head_le _ _) _

lemma row_eq (x : ℝ) : h.up.g x = a.g x + r := by
  rw [Tent.row_of_empty h.up h.empty, Tent.row_of_empty a h.empty]
  change a.row.lower (-r) x = _
  rw [Line.lower_apply,sub_neg_eq_add]

lemma valid : h.up.ValidCut c := by
  have e := ((h.head_le c).trans_lt h.head).le
  refine ⟨h.cut,e,e.trans ?_⟩
  rw [h.row_eq c]
  exact add_nonneg h.good h.hr

lemma account (x : ℝ) : h.up.W x ≤ max (a.W x) 0 + if c < x then r+p else 0 := by
  split
  · have f := h.head_le x
    have g := (h.row_eq x).le.trans (add_le_add_right (le_add_of_nonneg_right h.hp) _)
    have e := min_le_min f g
    rw [min_add_add_right] at e
    exact e.trans (add_le_add_left (le_max_left ..) _)
  · rename_i he
    rw [add_zero]
    exact (h.valid.nonpos (le_of_not_gt he)).trans (le_max_right ..)

lemma dummy {z : ℝ} (hz : 0 < z) :
    h.up.mask.dummy z ≤ a.mask.dummy z + p/c := by
  have e := dummy_bound r ⟨h.cut,h.valid.2.2⟩ (fun x _ => Tent.row_of_empty h.up h.empty x)
    h.hp hz le_rfl h.hp
  rwa [h.recover] at e

end Room
end RampTerminal
end

#print axioms RampTerminal.Room.dummy
#print axioms RampTerminal.Room.account

/-! The actual terminal table preserves the label and the entire index
set.  Its incremental charge for reads depends on the number of signals,
while the reference allowance depends on the number of rows. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField Real
open Certified.RationalRead.LocalBound.FiniteDemand
open Activation Thermal.Witness
open scoped Classical
namespace RampTerminal

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
    {L : Type} (V : View Plane L)
    {S : Sensors (𝓞 ℚ) L} {c r p : ℝ}

def raised (h : ∀ j, Room (S.tent j) c r p) : Sensors (𝓞 ℚ) L :=
  {S with tent := fun j => (h j).up}

lemma damp_raised (h : ∀ j, Room (S.tent j) c r p) :
    (raised h).damp (fun _ => r) (fun _ => p) (fun _ => 0) = S := by
  unfold raised Sensors.damp
  simp only [Room.recover]

lemma lower_raised (h : ∀ j, Room (S.tent j) c r 0) :
    (raised h).lower (fun _ => r) = S := by
  unfold raised Sensors.lower
  simp only [Room.down]

lemma dummy_raised (h : ∀ j, Room (S.tent j) c r p) {z : ℝ} (hz : 0 < z) :
    (raised h).dummy z ≤ S.dummy z + (Fintype.card S.I:ℝ)*(p/c) := by
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (h j).dummy hz)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  exact bound

theorem costs_raised [Fintype L] (h : ∀ j, Room (S.tent j) c r p) (hc : 0 < c) (hrp : 0 ≤ r+p)
    {A : Type} [Fintype A] (x : A → L → 𝓞 ℚ) (atSignal : S.I → A)
    (same : ∀ j, x (atSignal j) = S.z j) {z : ℝ} (hz : 0 < z) :
    Costs (plus Z) (point i V (raised h) z) (point i V S z)
      ((Fintype.card A:ℝ) * ((r+p)/c)) := by
  have step := by_signal Z i V (raised h) S x atSignal same
    (fun j => (S.tent j).mask.profile) (fun j => Sensors.Has.read V (S.has j))
    (fun _ => r+p) (fun _ => hrp) hc (fun j X => by
      rw [Tent.mask_profile]
      exact (h j).account (X 0)) hz
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using step

end RampTerminal
end

#print axioms RampTerminal.costs_raised
#print axioms RampTerminal.dummy_raised
#print axioms RampTerminal.damp_raised
#print axioms RampTerminal.lower_raised

/-! A real upward shift of every auxiliary row remains admissible up to
half the common cutoff.  This uses only the given chart and the original
upper bound b/X for the short window. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField Real
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness Primes Activation RampTerminal
open scoped Classical InnerProductSpace
namespace UniformDigits.Whole.End.Single
open BinaryCompute BinarySensorDepth
open BinaryAngles (Idx)
open BinomialRead
variable (v : Params) (n : ℕ)
    {outer core : Band} (reg : RegularL v.b v.m v.q outer core)

lemma terminal_room {d : ℝ} (hd : d ≤ (Disk.Binary.b v.t:ℝ)/Disk.Binary.X v.J v.t) :
    d*(5*v.b) < BinaryAngles.cutoff v / 2 := by
  have hb := base_lower v
  have h0 : (1:ℝ) ≤ v.b := by linarith only [hb]
  have hm : 32 ≤ (v.m:ℝ) := hb.trans (by exact_mod_cast v.b_le_m)
  have big : 32 ≤ (v.b:ℝ)^95 := hb.trans (le_self_pow₀ h0 (by decide))
  have small : 320 < (v.b:ℝ)^95 * v.m :=
    (by norm_num : (320:ℝ) < 32*32).trans_le (mul_le_mul big hm (by norm_num) (by positivity))
  rw [Disk.Binary.X,← BinaryExchange.base_eq v,← BinaryExchange.size_eq v,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hd
  refine (mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ 5*v.b)).trans_lt ?_
  rw [BinaryAngles.cutoff]
  field_simp
  linarith only [small]

lemma terminal_tent {r p : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p)
    (cut : r+p < BinaryAngles.cutoff v / 2) (j : (masks v n reg).I) :
    Room ((masks v n reg).tent j) (BinaryAngles.cutoff v / 2) r p := by
  rcases j with ⟨i,k⟩
  let A := plan v n reg i
  let c := BinaryAngles.cutoff v / 2
  have hc : 0 < c := half_pos (BinaryAngles.cutoff_pos v)
  have lower : 2*c ≤ A.l k := by
    rw [show 2*c = BinaryAngles.cutoff v by unfold c; ring]
    exact left v n reg i k
  have speed : 1 ≤ A.v := by
    change 1 ≤ 32*(v.m:ℝ)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast v.m_pos)
  have cut' : r+p < c := cut
  change Room (A.tent 0 k) c r p
  refine ⟨hc,hr,hp,?_,?_,inferInstanceAs (IsEmpty Empty)⟩
  · rw [A.front,A.a_zero,Intervals.V]
    linarith only [cut',mul_le_mul_of_nonneg_left lower A.hpos.le,
      mul_le_mul_of_nonneg_right A.steep hc.le,mul_le_mul_of_nonneg_right speed hc.le]
  · rw [A.back,Intervals.U]
    linarith only [mul_le_mul_of_nonneg_left (lower.trans (A.width k).le) A.hpos.le,
      mul_pos A.pos hc,mul_pos A.hpos hc]

#print axioms terminal_room
#print axioms terminal_tent
end UniformDigits.Whole.End.Single
end

/-! One read payment per integer and one reference payment per row.
The bounds below use the actual number of rows in the binary input. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField Real
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness Primes Activation RampTerminal
open scoped Classical InnerProductSpace
namespace UniformDigits.Whole.End.Single
open BinaryCompute BinarySensorDepth
open BinaryAngles (Idx)
open BinomialRead
variable (v : Params) (n : ℕ)
    {outer core : Band} (reg : RegularL v.b v.m v.q outer core)

lemma terminal_fee (hc : outer.card ≤ v.m^3) {d r p : ℝ}
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (read : r+p ≤ d*(5*v.b)) (reference : (v.m:ℝ)^5*p ≤ d) :
    (Fintype.card (Idx v n):ℝ)*((r+p)/(BinaryAngles.cutoff v/2)) +
    (Fintype.card (masks v n reg).I:ℝ)*(p/(BinaryAngles.cutoff v/2)) ≤
      d*(n*((v.m:ℝ)^2*(v.b:ℝ)^60)) := by
  have hm : 1 ≤ (v.m:ℝ) := by exact_mod_cast v.m_pos
  have hb := base_lower v
  have hb1 : 1 ≤ (v.b:ℝ) := by linarith only [hb]
  have hs : (Fintype.card (Idx v n):ℝ) ≤ (v.m:ℝ)*v.b^2*n :=
    by exact_mod_cast BinaryAngles.signal_count v n
  have ht : (Fintype.card (masks v n reg).I:ℝ) ≤ (n:ℝ)*v.m^5 :=
    by exact_mod_cast row_count v n reg hc
  have row : (Fintype.card (masks v n reg).I:ℝ)*p ≤ d*n := by
    apply (mul_le_mul_of_nonneg_right ht hp).trans
    rw [mul_assoc,mul_comm d]
    exact mul_le_mul_of_nonneg_left reference (Nat.cast_nonneg _)
  have read' := mul_le_mul hs read (add_nonneg hr hp) (by positivity)
  have nn : d*n ≤ d*n*((v.m:ℝ)*v.b^3) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hb1))
  have cut := half_pos (BinaryAngles.cutoff_pos v)
  rw [←mul_div_assoc, ←mul_div_assoc,←add_div]
  calc
    _ ≤ (6*d*n*v.m*v.b^3)/(BinaryAngles.cutoff v/2) :=
      div_le_div_of_nonneg_right (by linarith only [read',row,nn]) cut.le
    _ = d*(n*((v.m:ℝ)^2*((v.b:ℝ)^6*384))) := by
      rw [BinaryAngles.cutoff,div_div_eq_mul_div,div_inv_eq_mul]
      ring
    _ ≤ d*(n*((v.m:ℝ)^2*((v.b:ℝ)^6*(v.b:ℝ)^54))) := by
      gcongr
      exact (by norm_num : (384:ℝ) ≤ 32^54).trans (pow_le_pow_left₀ (by norm_num) hb _)
    _ = _ := by rw [←pow_add]

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)

theorem terminal_auxiliary (hc : outer.card ≤ v.m^3) {d r p : ℝ}
    (hd : 0 ≤ d) (cap : d ≤ (Disk.Binary.b v.t:ℝ)/Disk.Binary.X v.J v.t)
    (hr : 0 ≤ r) (hp : 0 ≤ p)
    (read : r+p ≤ d*(5*v.b)) (reference : (v.m:ℝ)^5*p ≤ d) :
    let S := masks v n reg
    ∃ U : Sensors (𝓞 ℚ) (Assign v n),
      U.damp (fun _ => r) (fun _ => p) (fun _ => 0) = S ∧
      (p = 0 → U.lower (fun _ => r) = S) ∧
      ∀ z > 0, Costs (plus Z) (point i (table v n) U z) (point i (table v n) S z)
        (d*(n*((v.m:ℝ)^2*(v.b:ℝ)^60)) - (U.dummy z-S.dummy z)) := by
  intro S
  let c := BinaryAngles.cutoff v / 2
  have hc' : 0 < c := half_pos (BinaryAngles.cutoff_pos v)
  have h : ∀ j, Room (S.tent j) c r p :=
    terminal_tent v n reg hr hp (read.trans_lt (terminal_room v cap))
  refine ⟨raised h,damp_raised h,?_,?_⟩
  · intro e
    subst p
    exact lower_raised h
  intro z hz
  have old := costs_raised Z i (table v n) h hc' (add_nonneg hr hp)
    (fun j a => (x v n j a : 𝓞 ℚ)) (fun j => j.1) (fun _ => rfl) hz
  apply old.mono
  have h1 := terminal_fee v n reg hc hd hr hp read reference
  have h2 := dummy_raised h hz
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (sub_le_iff_le_add'.mpr h2)).trans h1)

#print axioms terminal_fee
#print axioms terminal_auxiliary
end UniformDigits.Whole.End.Single
end

/-! The printed displacement and the uniform displacement both fit at
their specified heights.  The former changes the reference.  The latter
is an exact inverse of lowering all intercepts by the same amount. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField Real
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness Primes Activation RampTerminal
open scoped Classical InnerProductSpace
namespace UniformDigits.Whole.End.Single
open BinaryCompute BinarySensorDepth
open BinaryAngles (Idx)
open BinomialRead
variable (v : Params) (n : ℕ)
    {outer core : Band} (reg : RegularL v.b v.m v.q outer core)

def shortPeak : ℝ := (v.b:ℝ)/(2*(Disk.Binary.X v.J v.t:ℝ))

lemma peak_pos : 0 < shortPeak v :=
  div_pos (Nat.cast_pos.mpr v.b_pos)
    (mul_pos zero_lt_two (Nat.cast_pos.mpr (Disk.Binary.X_pos _ _)))

lemma peak_le : shortPeak v ≤ (Disk.Binary.b v.t:ℝ)/Disk.Binary.X v.J v.t := by
  rw [shortPeak,BinaryExchange.base_eq]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Disk.Binary.X_pos ..))
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))

lemma peak_price :
    shortPeak v * (n*((v.m:ℝ)^2*(v.b:ℝ)^60)) ≤ n/2 := by
  have hb := base_lower v
  have h1 : 1 ≤ (v.b:ℝ) := by linarith only [hb]
  have hm : 0 < (v.m:ℝ) := Nat.cast_pos.mpr v.m_pos
  rw [shortPeak, Disk.Binary.X,← BinaryExchange.base_eq v,← BinaryExchange.size_eq v,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  field_simp
  have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=39) h1) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith only [h]

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)

theorem terminal_paper (hc : outer.card ≤ v.m^3) :
    let S := masks v n reg
    let d := shortPeak v
    let p := d / (v.m:ℝ)^32
    let r := d * (4*v.b) - p
    ∃ U : Sensors (𝓞 ℚ) (Assign v n),
      U.damp (fun _ => r) (fun _ => p) (fun _ => 0) = S ∧
      ∀ z > 0, Panel.showRows (plus Z) (point i (table v n) U z) + Panel.value (plus Z) (U.dummy z)
        ≤ Panel.showRows (plus Z) (point i (table v n) S z) + Panel.value (plus Z) (S.dummy z+n/2) := by
  intro S d p r
  have hb := base_lower v
  have hm : 1 ≤ (v.m:ℝ) := by exact_mod_cast v.m_pos
  have hd : 0 < d := peak_pos v
  have hp : 0 ≤ p := by unfold p; positivity
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_self hd.le (one_le_pow₀ hm)).trans
    (le_mul_of_one_le_right hd.le (by linarith only [hb])))
  have read : r+p ≤ d*(5*v.b) := by
    rw [show r = d*(4*v.b)-p from rfl,sub_add_cancel]
    exact mul_le_mul_of_nonneg_left (by linarith only [hb]) hd.le
  have ref : (v.m:ℝ)^5*p ≤ d := by
    rw [show p = d / (v.m:ℝ)^32 from rfl,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide)) hd.le
  obtain ⟨U,back,_,actual⟩ :=
    terminal_auxiliary v n reg Z i hc hd.le (peak_le v) hr hp read ref
  refine ⟨U,back,fun z hz => ?_⟩
  have h := add_le_add_left (Panel.toCosts.mpr (actual z hz)) (Panel.value (plus Z) (U.dummy z))
  refine h.trans ?_
  rw [add_assoc,←Panel.value_add]
  refine add_le_add_right (Panel.value_le ?_) _
  linarith only [show d * (n*((v.m:ℝ)^2*(v.b:ℝ)^60)) ≤ n/2 from peak_price v n]

theorem terminal_uniform (hc : outer.card ≤ v.m^3) {d : ℝ} (hd : 0 ≤ d)
    (cap : d ≤ (Disk.Binary.b v.t:ℝ)/Disk.Binary.X v.J v.t/16) :
    let S := masks v n reg
    let r := d*(4*v.b+exp (-(3*v.b)))
    ∃ U : Sensors (𝓞 ℚ) (Assign v n),
      U.lower (fun _ => r) = S ∧
      ∀ z > 0, Costs (plus Z) (point i (table v n) U z) (point i (table v n) S z)
        (d*(n*((v.m:ℝ)^2*(v.b:ℝ)^60))) := by
  intro S r
  have hb := base_lower v
  have e := exp_le_one_iff.mpr (by have h : 0 ≤ (v.b:ℝ) := by positivity
                                   linarith only [h] : -(3*(v.b:ℝ)) ≤ 0)
  have read : r+0 ≤ d*(5*v.b) := by
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (by linarith only [hb,e]) hd
  have top : d ≤ (Disk.Binary.b v.t:ℝ)/Disk.Binary.X v.J v.t :=
    cap.trans (div_le_self (by positivity) (by norm_num))
  have hr : 0 ≤ r := by unfold r; positivity
  obtain ⟨U,_,back,actual⟩ :=
    terminal_auxiliary v n reg Z i hc hd top hr le_rfl read (by simpa using hd)
  refine ⟨U,back rfl,fun z hz => ?_⟩
  have eq : U.dummy z = S.dummy z := by
    rw [← show U.lower (fun _ => r) = S from back rfl]
    unfold Sensors.dummy
    exact Finset.sum_congr rfl fun j _ => (RampMass.dummy_lower (U.tent j) r z).symm
  apply (actual z hz).mono
  change d * _ - (U.dummy z-S.dummy z) ≤ _
  rw [eq,sub_self,sub_zero]

#print axioms terminal_paper
#print axioms terminal_uniform
end UniformDigits.Whole.End.Single
end

/-! The remaining numerical part of the paper estimate.  The two output
allowances are the bounds after their reads have ceased to be positive.
The auxiliary row on the left is the actual shifted table. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField Real
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness Primes Activation RampTerminal
open scoped Classical InnerProductSpace
namespace UniformDigits.Whole.End.Single
open BinaryCompute BinarySensorDepth
open BinaryAngles (Idx)
open BinomialRead
variable (v : Params) (n : ℕ)
    {outer core : Band} (reg : RegularL v.b v.m v.q outer core)
open RampBand (seed seed_pos)

lemma short_reference :
    2 * shortPeak v * (v.m:ℝ)^5 * (1/(v.m:ℝ)^8) * v.b * Disk.Binary.X v.J v.t ≤ 1/2 := by
  have hm := (base_lower v).trans (show (v.b:ℝ) ≤ v.m by exact_mod_cast v.b_le_m)
  have hp := Disk.Binary.X_pos v.J v.t
  have low : (v.b:ℝ)^2 ≤ (v.m:ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast v.b_le_m) _
  have h : 2*(v.b:ℝ)^2 ≤ (v.m:ℝ)^3 :=
    (mul_le_mul (by linarith only [hm] : (2:ℝ) ≤ v.m) low (by positivity)
      (by positivity)).trans_eq (pow_succ' (v.m:ℝ) 2).symm
  rw [shortPeak]
  field_simp
  linarith only [h]

lemma two_references (H : ℕ) :
    n * (2 * shortPeak v * (v.m:ℝ)^5 * (1/(v.m:ℝ)^8) * v.b * Disk.Binary.X v.J v.t +
      2 * (seed H/2) / seed H) ≤ n/2 + (n:ℝ) := by
  rw [show 2*(seed H/2) = seed H by ring, div_self (seed_pos H).ne']
  have h := mul_le_mul_of_nonneg_left (short_reference v) (Nat.cast_nonneg n)
  linarith only [h]

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
open Unified.Observation

theorem paper_bill (hc : outer.card ≤ v.m^3) (H : ℕ) (loss : ℝ) :
    let S := masks v n reg
    let d := shortPeak v
    let p := d / (v.m:ℝ)^32
    let r := d*(4*v.b) - p
    let aux (z : ℝ) := (∑ j : Idx v n, (plan v n reg j).price) -
      (∑ j : Idx v n, (plan v n reg j).gap z)
    let output := n * (2*d*(v.m:ℝ)^5*(1/(v.m:ℝ)^8)*v.b*Disk.Binary.X v.J v.t +
      2*(seed H/2)/seed H)
    ∃ U : Sensors (𝓞 ℚ) (Assign v n),
      U.damp (fun _ => r) (fun _ => p) (fun _ => 0) = S ∧
      ∀ z > 0, Panel.showRows (plus Z) (point i (table v n) U z) +
        Panel.value (plus Z) (U.dummy z + output + loss) ≤
        Panel.showRows (plus Z) (fun (_ : Unit) u => u.H (centerRaw K (table v n)).obj) +
          Panel.value (plus Z) (S.dummy z + aux z + 3*n + loss) := by
  intro S d p r aux output
  obtain ⟨U,back,high⟩ := terminal_paper v n reg Z i hc
  refine ⟨U,back,fun z hz => ?_⟩
  have paid := BinomialRead.initial Z i (table v n) (plan v n reg) (End.x v n) hz
  have residual := excess v n reg hc
  have charged := (high z hz).trans (add_le_add_left (Panel.toCosts.mpr paid) _)
  rw [Panel.value_add,Panel.value_add (plus Z) (U.dummy z),←add_assoc,←add_assoc]
  have e := add_le_add_left (add_le_add_left charged (Panel.value (plus Z) output))
    (Panel.value (plus Z) loss)
  refine e.trans ?_
  simp only [add_assoc,←Panel.value_add]
  apply add_le_add_right
  apply Panel.value_le
  have h : output ≤ (n:ℝ)/2+n := two_references v n H
  change aux z + ((∑ j : Idx v n, (plan v n reg j).excess) +
    (S.dummy z + (n/2 + (output + loss)))) ≤ _
  linarith only [h,residual]

#print axioms paper_bill
end UniformDigits.Whole.End.Single
end
