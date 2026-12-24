-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Certificates.Detection.RationalProgram
public import RH.Prices.Places.Joint.JointGround
public import RH.Certificates.Moves.RawWin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Round every location on the same mesh. Each finite list of rational
sites is eventually fixed. The rounding rule does not test rationality. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ}

def site (n : ℕ) : Plane → Plane := stepTo (PriceDescent.Named.Joint.period n)

lemma exact_site {a : Plane} (h : fixed a) : ∀ᶠ n : ℕ in atTop, site n a = a := by
  have eq : Survey.site (index a) = a := h
  filter_upwards [eventually_ge_atTop (PriceDescent.Named.Joint.coordinateLevel (index a))] with n hn
  exact (congrArg (site n) eq.symm).trans
    ((PriceDescent.Named.Joint.retained (hn.trans (Nat.le_succ _))).trans eq)

lemma grid_site (n : ℕ) (a : Plane) : fixed (site n a) := site_fixed _

lemma near (n : ℕ) (a : Plane) : dist (site n a) a ≤ Watch.ε n := by
  rw [dist_comm]
  exact (mesh_near _ a).trans
    (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (PriceDescent.Named.Joint.period_ge n)) _))

lemma approaches (a : Plane) : Tendsto (fun n => site n a) atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => near n a) ε_zero

lemma fixed_snap (a : Plane) : fixed (snap a) := site_fixed _

lemma grid_map {A : Type} (f : A → Plane) (hf : ∀ a, fixed (f a)) (x : Obj K A) :
    gridColumn (Obj.map f x) := by
  rw [gridColumn,Obj.map_map,show snap ∘ f = f from funext hf]

lemma grid_sum {a b : Plane} (ha : fixed a) (hb : fixed b) : fixed (a+b) := by
  apply fixed_iff.mpr
  intro i
  obtain ⟨x,hx⟩ := fixed_iff.mp ha i
  obtain ⟨y,hy⟩ := fixed_iff.mp hb i
  exact ⟨x+y,by change a i + b i = _;rw [hx,hy,Rat.cast_add]⟩

lemma grid_scale (q : ℚ) {a : Plane} (ha : fixed a) : fixed ((q:ℝ) • a) := by
  apply fixed_iff.mpr
  intro i
  obtain ⟨x,hx⟩ := fixed_iff.mp ha i
  exact ⟨q*x,by change (q:ℝ)*a i = _;rw [hx,Rat.cast_mul]⟩

lemma grid_in {x : Obj K Plane} (h : gridColumn x) {a} (ha : a ∈ x.supp) : fixed a := by
  rw [←show Obj.map snap x = x from h,Obj.supp_map] at ha
  obtain ⟨a,_,rfl⟩ := ha
  exact fixed_snap _

lemma keep_sites {k : Type} [Field k] {x : Obj k Plane} (h : ∀ i ∈ x.supp, fixed i) :
    ∀ᶠ n : ℕ in atTop, Obj.map (site n) x = x := by
  have e : ∀ᶠ n : ℕ in atTop, ∀ i ∈ x.supp, site n i = i :=
    (eventually_all_finite x.finite_supp).mpr (fun i hi => exact_site (h i hi))
  filter_upwards [e] with n hn
  exact (Obj.map_congr (x:=x) (f:=site n) (g:=id) hn).trans (Obj.map_id _)

lemma same {x : Obj K Plane} (h : gridColumn x) : ∀ᶠ n : ℕ in atTop, Obj.map (site n) x = x :=
  keep_sites (fun _ hi => grid_in h hi)

variable [NumberField K]

structure Price (G : Filter (Unified.Row K)) where
  w : ℚ ≃+* K
  ask : ∀ (c : Request) {r : RowCode}, c.emit = some r →
    ∀ᶠ u in G, r.holds 0 (u.H ∘ RationalRead.seen w)

omit [NumberField K] in
lemma repr (w : ℚ ≃+* K) {x : Obj K Plane} (e : gridColumn x) :
    ∃ c, RationalRead.seen w c = x := by
  obtain ⟨c,h⟩ := RawCode.covers w (Obj.map index x)
  exact ⟨c,by rw [RationalRead.seen,h,as_grid e]⟩

end ExactPrice.RationalOnly
end
