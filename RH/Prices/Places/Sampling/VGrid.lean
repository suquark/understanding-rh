-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Descent.VRead
public import RH.Prices.Compatibility.HScale
public import RH.Bounds.Upper.BillAction
public import RH.Certificates.Unified.RationalMove
public import RH.Geometry.Sharing.Lanes.PaperLabel
public import RH.Geometry.Sharing.Bounds.PaperTotal
import RH.Tensor.Scalars.Value
import Mathlib.Tactic.Positivity

/-! Fix a mesh before issuing a finite request. Every coefficient remains
    in the original field. Only the positions change. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
variable {K : Subfield ℂ} [NumberField K]

/-- The prime stays fixed while the integer tensor can change with the
mesh. On level n every price comes from the one specified task. -/
structure Track (K : Subfield ℂ) [NumberField K] where
  val : FinPlace K
  task : ℕ → Unified.Task K
  mem : ∀ n, val ∈ (task n).primes

/-- The multiplier a is fixed on the real readings. Its approximants
appear only on the rational tasks. -/
structure Track.At (v : Track K) (a : ℝ) : Prop where
  le : ∀ n, a ≤ ((v.task n).rate : ℝ)
  limit : Tendsto (fun n => ((v.task n).rate : ℝ)) atTop (𝓝 a)

lemma Track.At.ratio {v : Track K} {a : ℝ} (h : v.At a) (ha : 0 < a) :
    Tendsto (fun n => a / ((v.task n).rate : ℝ)) atTop (𝓝 1) := by
  have c : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  simpa only [div_self ha.ne'] using! c.div h.limit ha.ne'

def Track.current (v : Track K) (n : ℕ) : ↥(v.task n).primes := ⟨v.val,v.mem n⟩

variable (Z : Kit K) (v : Track K)

def series := (atTop : Filter ℕ).bind (fun n => (plus Z).map (fun u => (n,u)))

lemma level {P : ℕ × Unified.Row K → Prop} :
    (∀ᶠ z in series Z, P z) ↔ (∀ᶠ n : ℕ in atTop, ∀ᶠ u in plus Z, P (n,u)) := by
  simp only [series,eventually_bind,eventually_map]

lemma forget : Filter.map Prod.snd (series Z) = plus Z := by
  apply Filter.ext
  intro t
  change (∀ᶠ z in series Z, z.2 ∈ t) ↔ (∀ᶠ u in plus Z, u ∈ t)
  rw [level]
  exact ⟨fun h => h.exists.choose_spec,fun h => Eventually.of_forall fun _ => h⟩

lemma global_nn (x : Obj K Plane) :
    ∀ᶠ u in plus Z, 0 ≤ u.H x := by
  apply (above_plus Z).mpr
  refine Eventually.of_forall fun r w _ => ?_
  unfold Unified.Row.H response
  exact mul_nonneg (div_nonneg (le_max_left ..) (log_nonneg (by norm_num)))
    (log_nonneg (by norm_num))

lemma paid_hat {d : Unified.Task K} {a : ℝ} (ha : a ≤ (d.rate : ℝ))
    {u : Unified.Row K} {x : Obj K Plane} (hx : 0 ≤ u.H x) :
    a * d.hat u.H x ≤ u.H x := by
  rw [Unified.Task.hat, ← mul_div_assoc,div_le_iff₀ d.rate_real,mul_comm]
  exact mul_le_mul_of_nonneg_left ha hx

lemma chart (s : Finset Plane) (n : ℕ) : RationalSites (s.image (stepTo n)) := by
  apply rat_iff.mpr
  intro x h
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
  exact site_fixed _

variable {X : Type} [Finite X]

omit [Finite X] in
lemma support {s : Finset Plane} {L : Layout Plane X} (sub : L.supp ⊆ s) (n : ℕ) :
    (L.map (stepTo n)).supp ⊆ s.image (stepTo n) := by
  simpa only [Layout.supp_map,Finset.coe_image] using Set.image_mono (f:=stepTo n) sub

omit [NumberField K] in
lemma shown_grid (n : ℕ) (x : Obj K Plane) : gridColumn (Obj.map (stepTo n) x) := by
  change Obj.map snap (Obj.map (stepTo n) x) = _
  rw [Obj.map_map]
  exact congrArg (fun f => Obj.map f x) (funext fun _ => site_fixed _)

def entry (n : ℕ) (x : Live K Plane) : Ceiling.Entry K :=
  ⟨Obj.map (stepTo n) x.val,shown_grid n x.val,
    fun h => nonZeroDivisors.ne_zero x.property ((Obj.map_eq_zero ..).mp h)⟩

def rate (z : ℕ × Unified.Row K) (x : Live K Plane) := z.2.P (v.task z.1) (v.current z.1) (Obj.map (stepTo z.1) x.val)

def reading (a : ℝ) (z : ℕ × Unified.Row K) (x : Live K Plane) := a * rate v z x

lemma times (x y : Live K Plane) :
    ∀ᶠ z in series Z, rate v z (x*y) = rate v z x + rate v z y := by
  apply (level Z).mpr
  apply Eventually.of_forall
  intro n
  filter_upwards [(product Z (v.task n) (v.current n) (entry n x) (entry n y)).filter_mono (plus_le Z)] with u h
  change u.P (v.task n) (v.current n) (Obj.map (stepTo n) (x.val*y.val)) = _
  rw [map_mul]
  exact h

lemma contract {x y : Live K Plane} (e : PriceDescent.Kernel Plane v.val.abv x y) :
    ∀ᶠ z in series Z, rate v z y ≤ rate v z x := by
  obtain ⟨L,M,T,U,ht,hu,f,pure,small,eq⟩ := e
  apply (level Z).mpr
  apply Eventually.of_forall
  intro n
  have lift : ((L.map (stepTo n)).prod (M.map (stepTo n))).Pure f := by
    rw [← Layout.map_prod]; exact pure.map _
  have h := hot Z (v.task n) (v.current n) ⟨∅,by simp [RationalSites],
    .kernel _ _ T U ht hu f lift (fun i => (v.val.abv_le_one_iff _).mp (small i)) eq⟩ (by
      simp only [hits,LocalTest.map,show Obj.map snap (ticket (L.map (stepTo n)) T) = _
        from shown_grid n (ticket L T),show Obj.map snap (ticket (M.map (stepTo n)) U) = _
        from shown_grid n (ticket M U)]
      rfl)
  filter_upwards [h.filter_mono (plus_le Z)] with u hu
  exact sub_nonpos.mp hu

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
