module
public import RH.Prices.WireGrid.Geometry.WireBasic
public import RH.Prices.Market.RowBuy
public import RH.Prices.Layer.StockMotionRows
public import RH.Prices.Joint.Bridge
public import RH.Prices.Joint.Upper
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Read a single contraction on the original basic prices. Only old
singleton comparisons and the given binary distances enter this argument. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.Shifts
variable {K I ι : Type} [Field K]
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open Certified.Kit.LocalSheet.Dynamic

def baseRows (K : Type) [Field K] [h : (basic (allowedKit K)).NeBot] : Rows K Plane :=
  ⟨_,h,WireUpper.basic_sheet (WireUpper.allowed K),
    fun x => ⟨_,bounded (allowedKit K) x⟩⟩

private lemma straight (a b : Plane) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Between dist a b ((1-t) • a + t • b) t := by
  simp only [Between,dist_eq_norm]
  rw [show a - ((1-t) • a + t • b) = t • (a-b) by module,
      show (1-t) • a + t • b - b = (1-t) • (a-b) by module,
      norm_smul,Real.norm_of_nonneg ht.1,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 600000 in
theorem from_point [Fintype ι] (X : Obj K ι) (nz : X ≠ 0) (f : ι → Plane)
    (o : Plane) {t δ : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᶠ p in basic (allowedKit K), p (Obj.map (fun i => (1-t) • o + t • f i) X) ≤
      t*p (Obj.map f X) + δ := by
  by_cases live : (basic (allowedKit K)).NeBot
  case neg => rw [not_neBot.mp live]; simp
  let A := baseRows K
  let g (i : ι) := (1-t) • o + t • f i
  let pos : Option ι ⊕ ι → Plane := Sum.elim (fun i => i.elim o f) g
  let left (_ : ι) : Option ι ⊕ ι := .inl none
  let right (i : ι) : Option ι ⊕ ι := .inl (some i)
  let middle (i : ι) : Option ι ⊕ ι := .inr i
  let B := viewed A pos
  have mid (i : ι) : B.sees (fun d => Between d (left i) (right i) (middle i) t) := by
    apply eventually_map.mpr
    filter_upwards [WireUpper.basic_edge (allowedKit K) o (g i),
      WireUpper.basic_edge (allowedKit K) (g i) (f i),WireUpper.basic_edge (allowedKit K) o (f i)]
      with p x y z
    have eq (a b) : distTable (p ∘ Obj.map pos) a b = distTable p (pos a) (pos b) :=
      mapped p a b
    simp only [Between,eq]
    change distTable p o (g i) = t*distTable p o (f i) ∧
      distTable p (g i) (f i) = (1-t)*distTable p o (f i)
    rw [x,y,z]
    exact straight o (f i) ht
  obtain ⟨r,rfl⟩ := X.exists_rep
  have hn : r.val ≠ 0 := Raw.obj_ne.mp nz
  have test := (ofSheet B.laws B.cap).upper ht left right middle
    (fun i => (mid i).mono fun _ h => fee_between h) univ
    (fun i hi => (hi (mem_univ i)).elim) r.lay r.val hn hd
  have m : ∀ᶠ p in A.rows,
      p (Obj.map pos (Obj.map middle r.obj)) ≤
      (1-t)*p (Obj.map pos (Obj.map left r.obj)) + t*p (Obj.map pos (Obj.map right r.obj)) + δ := by
    filter_upwards [eventually_map.mp test] with p h
    rw [← Raw.map_obj,← Raw.map_obj,← Raw.map_obj]
    exact h
  filter_upwards [m,colocate A r.obj o] with p u zero
  rw [Obj.map_map,Obj.map_map,Obj.map_map] at u
  change p (Obj.map g r.obj) ≤ (1-t)*p (Obj.map (fun _ => o) r.obj) + t*p (Obj.map f r.obj) + δ at u
  rwa [zero,mul_zero,zero_add] at u

end FiniteStock.Shifts
end
