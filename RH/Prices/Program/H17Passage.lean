module
public import RH.Prices.Program.H17Plan
import all RH.Prices.Supply.Supply

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter HeightCount GridApprox Book Schedule Tensor.Tropical.Units
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows

variable {K : Type} [Field K]

open OneTarget
namespace Plan

def power (x : Obj K Plane) (n : ℕ) :
    Plan fun p => x ≠ 0 → p (x^n) = n*p x := by
  induction n with
  | zero => exact simple fun p _ => by simp [p.one]
  | succ n ih =>
    refine ((mul (x^n) x).both ih).thenDo fun p h nx => ?_
    rw [pow_succ,h.1 (pow_ne_zero _ nx) nx,h.2 nx,Nat.cast_succ,add_mul,one_mul]

/-- If the alphabet fits in n bits, n copies of the two-letter wire suffice. -/
def wire_budget (f g : Plane) (U : Type) [Finite U] [Nonempty U]
    {n : ℕ} (fits : bits U ≤ n) :
    Plan fun p : Table K => p (Raw.edge K f g U).obj ≤ dist f g * n := by
  let w := (Raw.edge K f g (Fin 2)).obj
  have take : (w^n).Res (Raw.edge K f g U).obj := by
    unfold w
    rw [Raw.edge_label,Raw.edge_label,Raw.label_pow]
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two] using fits
  refine ((res take).both ((power w n).both (binary f g))).thenDo fun p h => ?_
  refine h.1.trans_eq ?_
  rw [h.2.1 (Raw.edge_ne K f g (Fin 2)),mul_comm]
  exact congrArg (· * (n:ℝ)) h.2.2

def transport {J : Type} [Fintype J] (f g : J → Plane)
    (U : Type) [Finite U] [Nonempty U] {n : ℕ} (fits : bits U ≤ n) {x y : Obj K Plane}
    (move : (x * ∏ i, (Raw.edge K (f i) (g i) U).obj).Res y) :
    Plan fun p => p y ≤ p x + (∑ i, dist (f i) (g i)) * n := by
  let E (i : J) := (Raw.edge K (f i) (g i) U).obj
  have unit (i : J) : E i ≠ 0 := Raw.edge_ne _ _ _ _
  have pay : Plan fun p => p (∏ i, E i) ≤ (∑ i, dist (f i) (g i)) * n := by
    have bill : Plan fun p => p (∏ i, E i) = ∑ i, p (E i) := by
      refine direct ∅ fun d _ r => ?_
      filter_upwards [r.finite_product Finset.univ (Obj.map d.index ∘ E)
        (fun i => (Obj.map_eq_zero d.index _).not.mpr (unit i))] with w law
      intro p eq
      simpa only [eq,readAt,Function.comp_apply,map_prod] using law
    refine (bill.both (all fun i => wire_budget (K:=K) (f i) (g i) U fits)).thenDo fun p h => ?_
    rw [h.1,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => h.2 i
  by_cases nz : y ≠ 0
  case neg =>
    exact simple fun p => by
      rw [not_not.mp nz,p.zero]
      exact add_nonneg (p.nn x) (mul_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (Nat.cast_nonneg _))
  have live := move.ne nz
  refine ((res move).both ((mul x (∏ i, E i)).both pay)).thenDo fun p h => ?_
  exact h.1.trans ((h.2.1 (left_ne_zero_of_mul live) (right_ne_zero_of_mul live)).trans_le
    (add_le_add_right h.2.2 _))

def travel {J : Type} [Fintype J] (a : Raw K J) (f g : J → Plane)
    {n : ℕ} (fits : bits a.X ≤ n) :
    Plan fun p => p (Obj.map f a.obj) ≤ p (Obj.map g a.obj) +
      (∑ i, dist (f i) (g i)) * n := by
  by_cases z : a.obj = 0
  · exact simple fun p => by
      rw [z,map_zero,map_zero]
      exact le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)
        (Nat.cast_nonneg _))
  have : Nonempty a.X := (a.exists_ne z).elim fun x _ => ⟨x⟩
  let c (i : J) (x : a.X) := (a.lay.coord i x).out
  have h (i : J) : a.lay.At i (c i) := (a.lay.at_coord i).then_apply _
  have sep (y v : a.X) (e : ∀ i, c i y = c i v) : y = v := by
    refine a.lay.separate (fun i => ?_)
    rw [← a.lay.coord_eq_iff]
    simpa only [c,Layout.coord_out] using congrArg (a.lay.coord i) (e i)
  exact transport f g a.X fits (relay a.val (a.lay.map g) (a.lay.map f) c f g
    (fun i => (h i).map _) (fun i => (h i).map _) sep)

end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows
end

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter HeightCount GridApprox Book Schedule Tensor.Tropical.Units
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows

variable {K : Type} [Field K]

open OneTarget

namespace Plan
variable {T : Obj K Plane} {B : Kit K} (t : Card B T)

lemma travel_budget (r : Raw K t.d.SlotOf) (hr : r.obj ∣ t.a.T) :
    bits r.X ≤ coinBits t.a.T ∧
      (∑ i, dist (position (t.a.u i)) (t.d.X i)) * max 1 (coinBits t.a.T:ℝ) ≤ 1/64 := by
  obtain ⟨w,eq,close⟩ := t.ok.2.2
  let n := Ticket.widthBits (Nat.card w.X)
  let γ := (1/64)/(Fintype.card t.d.SlotOf * (n:ℝ) + 1)
  have gp : 0 < γ := by unfold γ; positivity
  have nz : w.obj ≠ 0 := eq.symm ▸ t.a.nz
  have b : bits r.X ≤ coinBits t.a.T := by
    rw [←eq]
    exact (Certified.Kit.part_bits w r nz (eq.symm ▸ hr)).trans (bits_le_coins w nz)
  have width : coinBits t.a.T ≤ n := by
    rw [←eq]
    change (if w.obj = 0 then 0 else Nat.clog 2 (Nat.card w.X)) ≤ n
    rw [ite_eq_right nz,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have sum : (∑ i,dist (position (t.a.u i)) (t.d.X i)) ≤ Fintype.card t.d.SlotOf * γ := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      show dist (position (t.a.u i)) (t.d.X i) ≤ γ from (dist_comm _ _).trans_le
        ((close i).trans_le (min_le_right _ _)).le)
  have bound : max 1 (coinBits t.a.T:ℝ) ≤ (n:ℝ) := by
    exact max_le (by exact_mod_cast (show 1 ≤ n from Nat.succ_le_succ (Nat.zero_le _)))
      (Nat.cast_le.mpr width)
  refine ⟨b,(mul_le_mul sum bound (le_trans zero_le_one (le_max_left ..)) (by positivity)).trans ?_⟩
  have endpt : γ * (Fintype.card t.d.SlotOf * (n:ℝ) + 1) = 1/64 :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [endpt,gp]

def shift (u v : Raw K Plane) (nz : T ≠ 0) (part : u.obj ∣ T)
    (size : bits v.X = bits u.X) (sites : v.obj.supp ⊆ u.obj.supp) :
    Plan fun p => p (Obj.map t.substitute v.obj) ≤ p v.obj + 1/64 := by
  have low : (u.map t.d.index).obj ∣ t.a.T := by
    rw [t.ok.1,Raw.map_obj]
    exact map_dvd (Obj.map t.d.index) part
  obtain ⟨fits,bill⟩ := travel_budget t (u.map t.d.index) low
  have support := sites.trans ((Obj.supp_of_dvd nz part).trans t.d.cover)
  have lift : Obj.map t.d.X (Obj.map t.d.index v.obj) = v.obj :=
    seat_keep t.d.order t.d.hub v.obj support
  let a := travel (v.map t.d.index) (position ∘ t.a.u) t.d.X
    (n:=coinBits t.a.T) (show bits v.X ≤ coinBits t.a.T from size.trans_le fits)
  refine a.thenDo fun p h => ?_
  rw [Raw.map_obj,lift,Obj.map_map] at h
  exact h.trans (add_le_add_right ((mul_le_mul_of_nonneg_left (le_max_right ..)
    (Finset.sum_nonneg fun _ _ => dist_nonneg)).trans bill) _)

variable {S X : Type} [Finite S] [Fintype X]

def replacement (s : S → Plane) (L : Layout S X) (z v : X → K)
    (nz : T ≠ 0) (part : Obj.map s (Raw.of L z).obj ∣ T) :
    Plan fun p => p (Obj.map t.substitute (Obj.map s (Raw.of L v).obj)) ≤
      p (Obj.map s (Raw.of L v).obj) + 1/64 := by
  let a (y : X → K) := (Raw.of L y).map s
  have eq (y) : (a y).obj = Obj.map s (Raw.of L y).obj := Raw.map_obj ..
  have use : (a z).obj ∣ T := (eq z).symm ▸ part
  have live : (a z).obj ≠ 0 := by
    obtain ⟨w,c⟩ := use
    exact left_ne_zero_of_mul (c ▸ nz : (a z).obj*w ≠ 0)
  have sites : (a v).obj.supp ⊆ (a z).obj.supp := by
    rw [Obj.supp_obj live]
    exact Obj.supp_obj_le (a v)
  exact (shift t (a z) (a v) nz use rfl sites).thenDo fun p r => by rwa [eq] at r

end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows
end
