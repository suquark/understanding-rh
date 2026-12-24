module
public import RH.Prices.Fractions.AffTests
public import RH.Prices.Requests.TargetBounds
public import RH.Geometry.Reflection.Separation.StickRules
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The registered comparisons give singleton prices and the cost of a wire between two points in the plane. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open OneTarget Finset
open scoped Classical Pointwise
namespace WireUpper
variable {K ι I : Type} [Field K] [Fintype ι] [Nonempty ι] {Z : Kit K}

/-- Require the singleton comparisons used by the finite price rules. -/
def Registered (Z : Kit K) := ∀ {J : Type} [Fintype J] {x : Obj K J}
    (hx : x ≠ 0) (V : Menu K J), Cert (Menu.single x hx) V →
      (Z.rules J).use (Menu.single x hx) (atoms V)

lemma allowed (K : Type) [Field K] : Registered (allowedKit K) :=
  fun hx _ c => Certified.leaves c rfl hx

/-- All affine price rules can be read on one sufficiently late request. -/
lemma basic_sheet (reg : Registered Z) : Sheet (basic Z) id := by
  have each {T : Obj K Plane} (d : Sites T) (r : Replies Z d.X) : Sheet atTop r.price := by
    refine ⟨r.law.zero,r.law.pos,r.law.mul,?_⟩
    intro x Y hx c
    filter_upwards [r.choose_entry hx Y (reg hx Y c)] with w hit
    obtain ⟨y,hy,_,le⟩ := hit
    exact ⟨y,hy,le⟩
  exact ⟨⟨∅,fun d _ r => ((each d r).pull d.index).zero⟩,
    fun x => ⟨∅,fun d _ r => ((each d r).pull d.index).nonneg x⟩,
    fun hx hy => ⟨∅,fun d _ r => ((each d r).pull d.index).mul hx hy⟩,
    fun hx c => ⟨∅,fun d _ r => ((each d r).pull d.index).tx hx c⟩⟩

lemma basic_edge (Z : Kit K) (i j : Plane) :
    ∀ᶠ p in basic Z, distTable p i j = dist i j := by
  refine ⟨{i,j},fun d sub r => Eventually.of_forall fun w => ?_⟩
  simp only [Set.mem_ofPred_eq,distTable,Function.comp_apply,← Raw.map_obj,Raw.map_edge,r.two,
    d.site (sub (by simp : i ∈ ({i,j} : Finset Plane))),
    d.site (sub (by simp : j ∈ ({i,j} : Finset Plane)))]

end WireUpper
end
