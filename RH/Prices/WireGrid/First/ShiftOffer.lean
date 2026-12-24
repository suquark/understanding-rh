module
public import RH.Prices.WireGrid.First.ShiftChoose
public import RH.Prices.WireGrid.First.ShiftAmplify
public import RH.Prices.WireGrid.Second.EndLength
import Mathlib.Tactic.Linarith

/-! Produce the finite data from the current single-cap obstruction.
The geometric facts below are used to price the fixed supplies later.
They are not fields of the finite ticket. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.Shifts
open CubeMean
variable {K I ι : Type} [Field K]
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open WireTicket Flow
variable [NumberField K] [TensorHeight.Rows K]

lemma reserve_map (f : ι → I) (Y : Obj K ι) :
    TensorHeight.Reserve.cost (Obj.map f Y) = TensorHeight.Reserve.cost Y := by
  obtain ⟨y,rfl⟩ := Y.exists_rep
  rw [←Raw.map_obj]
  rfl

def inputScale (Q : Finset (Obj K Plane × ℚ)) (r τ : ℚ) : ℕ :=
  inputLength r τ (∑ q ∈ Q, TensorHeight.Reserve.cost q.1)

lemma choose_scale (Q : Finset (Obj K Plane × ℚ)) {r τ : ℚ} (hr : 0 < r) (hτ : 0 < τ) :
    0 < inputScale Q r τ ∧ ∀ q ∈ Q,
      r*(TensorHeight.Reserve.cost q.1:ℚ) ≤ inputScale Q r τ*(τ/2) := by
  refine ⟨Nat.succ_pos _,fun q hq => ?_⟩
  have le : TensorHeight.Reserve.cost q.1 ≤ ∑ z ∈ Q, TensorHeight.Reserve.cost z.1 :=
    single_le_sum (f:=fun z => TensorHeight.Reserve.cost z.1) (fun _ _ => Nat.zero_le _) hq
  rw [←div_le_iff₀ (half_pos hτ),←div_mul_eq_mul_div]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (div_pos hr (half_pos hτ)).le).trans ?_
  rw [inputScale,inputLength,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

/-- On the old support, the second location of each input is actually
b times its original location. No condition on unused sites is needed. -/
def Enlarged {n : ℕ} [Fintype ι] (data : Ticket K ι I n) (X : ι → Plane) :=
  ∀ q ∈ data.Q, ∀ i ∈ q.1.supp, X (data.a i) = expand data.b (X i)

variable {T : Obj K Plane} {Q : Finset (Obj K Plane × ℚ)} {r u : ℚ}

set_option maxHeartbeats 950000 in
theorem offer (hr : 0 < r) (hu : 1 ≤ u) (nz : T ≠ 0)
    (live : ∀ y ∈ realFees Q, y.1 ≠ 0) (sale : Sale Q r T u)
    (bad : ¬ Compatible (basic (allowedKit K)) (insert (T,(u:ℝ)) (realFees Q)))
    (nn : ∀ q ∈ Q, 0 ≤ q.2) :
    ∃ d : Sites (1 : Obj K Plane), (∀ q ∈ Q, q.1.supp ⊆ d.P) ∧
      ∃ (n : ℕ) (J : Type) (_ : Fintype J) (data : Ticket K d.SlotOf J n)
        (f : J → Plane) (z : Slots d.SlotOf n → Plane),
        data.r = r ∧ data.u = u ∧ data.T = Obj.map d.index T ∧ data.Q = shifted d.index Q ∧
        Enlarged data d.X ∧ Placed d.X (r+1) data.table f z ∧
        Cert (lhs data.test.list) (rhs data.test.list) := by
  obtain ⟨τ,hτ,blocked⟩ := enlarge nz live bad
  let b := inputScale Q r τ
  obtain ⟨hb,large⟩ := choose_scale Q hr hτ
  let S := Q.biUnion fun y => y.1.finite_supp.toFinset
  let Y := bundle T u Q (expand b) b τ
  obtain ⟨d,cov,supp,B,n,J,inst,R,f,z,placed,reject,prev⟩ :=
    select Y S (show 0 < r+1 by positivity) (bundle_live nz live (expand b) b τ u) (blocked b hb)
  have keep (q) (hq : q ∈ Q) : q.1.supp ⊆ d.P :=
    fun i hi => cov (mem_biUnion.mpr ⟨q,hq,by simpa using hi⟩)
  let a := d.index ∘ expand b ∘ d.X
  have other (q) (hq : q ∈ Q) (i) (hi : i ∈ q.1.supp) : expand b i ∈ d.P := by
    have inc : (dilate b q.1,(b:ℚ)*(q.2+τ)) ∈ Y :=
      mem_insert_of_mem (mem_image_of_mem (fun y => (Obj.map (expand b) y.1,(b:ℚ)*(y.2+τ))) hq)
    apply supp _ inc
    change expand b i ∈ (Obj.map (expand b) q.1).supp
    rw [Obj.supp_map]
    exact Set.mem_image_of_mem _ hi
  have linked (i j) : r ≤ R.wire i j := by
    have h := placed.quote i j
    refine Rat.cast_le.mp (show (r:ℝ) ≤ (R.wire i j:ℝ) from ?_)
    push_cast at h
    linarith only [h,show 0 ≤ dist (f i) (f j) from dist_nonneg]
  unfold Y at reject
  rw [reindex d T Q u τ b keep] at reject
  let data : Ticket K d.SlotOf J n := {
    T := Obj.map d.index T
    Q := shifted d.index Q
    a := a
    r := r
    u := u
    τ := τ
    b := b
    test := B
    table := R
    positive := hr
    cap := hu
    slack := hτ
    scale := hb
    endpoint := placed.positive
    nonnegative := by
      intro w hw
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
      exact nn q hq
    enough := by
      intro w hw
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
      simp only [reserve_map]
      exact large q hq
    links := linked
    sale := sale.map d.index
    refuse := (R.rejection B _ _ _).mp reject
  }
  refine ⟨d,keep,n,J,inst,data,f,z,rfl,rfl,rfl,rfl,?_,placed,prev⟩
  intro w hw i hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
  change i ∈ (Obj.map d.index q.1).supp at hi
  rw [Obj.supp_map] at hi
  obtain ⟨j,hj,rfl⟩ := hi
  change d.X (d.index (expand b (d.X (d.index j)))) = expand b (d.X (d.index j))
  rw [d.site (keep q hq hj),d.site (other q hq j hj)]

end FiniteStock.Shifts
end
