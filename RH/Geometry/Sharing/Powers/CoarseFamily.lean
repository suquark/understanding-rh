module
public import RH.Prices.Station.TrialBasic
public import RH.Prices.Places.Projection.ResidueMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Before computing the cost of a common label, send it from the origin
along one wire to each site. This supplies both the binary addition fee and
a uniform bound on the price of every fixed tensor. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent Window Envelope.Setting
open Certified Certified.Watch Filter Real
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace Certified.Watch.Width
variable {K : Type} [Field K] (Z : Kit K)

def starWidth (s : Finset Plane) := ∑ x : s, dist x.val 0

private lemma star {I : Type} [Fintype I] (f : I → Plane) (A : Type) [Finite A] :
    (∏ i, (Raw.edge K (f i) 0 A).obj).Res (Raw.label K f A).obj := by
  let r := Raw.label K f A
  let c (i : I) (x : I → A) := x i
  let g := fun _ : Plane => (0:Plane)
  have h (i : I) : r.lay.At (f i) (c i) := fun _ _ e => e i rfl
  have alone : (1 : Obj K Plane).Res (Raw.of (r.lay.map g) r.val).obj := by
    apply Obj.Res.pure one_ne_zero
    exact Layout.At.pure (s:=0) (fun _ _ e => congrArg r.val (r.lay.separate (fun i => e i rfl)))
  have take := TensorPrice.relay r.val (r.lay.map g) r.lay c f (fun _ => 0)
    (fun i => (h i).map _) h (fun _ _ e => funext e)
  simpa only [one_mul] using (alone.mul (.refl _)).trans take

private lemma star_price {I : Type} (f : I → Plane) (A : Type) [Finite A] [Nonempty A]
    (s : Finset I) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in trial Z, natPage p (∏ i ∈ s, (Raw.edge K (f i) 0 A).obj) ≤
      (∑ i ∈ s, dist (f i) 0) * log (Nat.card A) + δ := by
  induction s using Finset.induction_on generalizing δ with
  | empty =>
    filter_upwards [trial_one Z] with p e
    simpa [natPage,e] using hd.le
  | @insert i s hi ih =>
    have nz (i) := Raw.edge_ne K (f i) 0 A
    filter_upwards [trial_mul Z (nz i) (Finset.prod_ne_zero_iff.mpr fun j (_ : j ∈ s) => nz j),
      trial_wire Z (f i) 0 A (half_pos hd),ih (half_pos hd)] with p eq w h
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    unfold natPage at h ⊢
    rw [eq,add_mul,add_mul]
    linarith only [h,(abs_le.mp w).2]

lemma star_label (s : Finset Plane) (A : Type) [Finite A] [Nonempty A]
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in trial Z, natPage p (tag K s A) ≤ starWidth s * log (Nat.card A) + δ := by
  let f : s → Plane := Subtype.val
  filter_upwards [trial_res Z (star f A),star_price Z f A Finset.univ hd] with p le pay
  exact (mul_le_mul_of_nonneg_right le (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans pay

abbrev coarsePrice (p : Obj K Plane → ℝ) (x : Live K Plane) := natPage p x.val

theorem coarse_rows : Window.Local (trial Z) starWidth (trivAV K) coarsePrice where
  mul x y := by
    filter_upwards [trial_mul Z (nonZeroDivisors.ne_zero x.property)
      (nonZeroDivisors.ne_zero y.property)] with p h
    exact (congrArg (· * log 2) h).trans (add_mul ..)
  kernel := by
    rintro _ _ ⟨L,M,T,U,ht,hu,f,pure,_,eq⟩
    have r : (Raw.of L T).obj.Res (Raw.of M U).obj := Obj.res_obj.mpr
      ((Layout.res_iff L M T U).mpr ⟨f,pure,eq⟩)
    exact (trial_res Z r).mono fun _ h =>
      mul_le_mul_of_nonneg_right h (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  sum := by
    rintro _ _ _ _ ⟨s,_,L,sub,T,U,_,_,nz⟩ δ hd
    have rel : (sharedBit K s).Res (sharedBit K L.finite_supp.toFinset) := by
      refine Raw.label_drop K ?_
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨i,sub (L.finite_supp.mem_toFinset.mp i.property)⟩,rfl⟩
    filter_upwards [trial_ask Z (.binary L T U nz),trial_res Z rel,
       star_label Z s (Fin 2) hd] with p e le c
    rw [pair_iff,add_zero] at e
    rw [Nat.card_fin,Nat.cast_ofNat] at c
    have lo := mul_le_mul_of_nonneg_right le (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    exact e.trans ((add_le_add le_rfl (lo.trans c)).trans_eq (add_assoc ..).symm)

theorem coarse_bounds : Window.Bounds (trial Z) starWidth (trivAV K) coarsePrice where
  nn s _ := Finset.sum_nonneg fun _ _ => dist_nonneg
  bounded x := by
    obtain ⟨a,ht,rfl⟩ := Live.exists_raw x
    have : Nonempty a.X := ⟨(Function.ne_iff.mp ht).choose⟩
    let s := insert (0:Plane) a.lay.finite_supp.toFinset
    have law : (tag K s a.X).Res (Raw.of a.lay a.val).obj := by
      apply Raw.format _ a
      rw [Subtype.range_val]
      intro x hx
      exact Finset.mem_insert_of_mem ((a.lay.finite_supp.mem_toFinset).mpr hx)
    refine ⟨starWidth s * log (Nat.card a.X)+1,?_⟩
    filter_upwards [trial_res Z law,star_label Z s a.X one_pos] with p le pay
    exact (mul_le_mul_of_nonneg_right le (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans pay
  scalar c hc := by
    have pure : (1 : Obj K Plane).Res (PriceDescent.scalar Plane hc).val :=
      Obj.Res.pure one_ne_zero ((Layout.subsingle Plane Unit).pure_const c)
    filter_upwards [trial_res Z pure,trial_nn Z,trial_one Z] with p le nn one
    have eq := le_antisymm (le.trans_eq one) (nn _)
    rw [coarsePrice,natPage,eq,zero_mul,trivAV_eq_one hc,log_one]
  label s A _ _ _ _ hd := by
    obtain ⟨a⟩ := ‹Nonempty A›
    have ht : shared s A K ≠ 0 :=
      Function.ne_iff.mpr ⟨fun _ => a,by simp [shared]⟩
    filter_upwards [star_label Z s A hd] with p h
    rw [read_of _ ht,WithBot.coe_le_coe]
    exact h

def coarseFamily : Window.Family (trial Z) (trivAV K) (id : Plane → Plane) where
  val := coarsePrice
  width := starWidth
  length := fun _ => dist
  geometry := .inl rfl
  exact := coarse_rows Z
  bounds := coarse_bounds Z
  channelNear a b A _ _ _ hd := trial_wire Z a b A hd

theorem coarse_calibrated : (coarseFamily Z).Calibrated := rfl

end Certified.Watch.Width
end
