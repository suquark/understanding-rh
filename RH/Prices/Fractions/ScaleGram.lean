module
public import RH.Prices.Fractions.ScaleLattice
public import RH.Prices.Fractions.ScaleIntrinsic
public import RH.Prices.Planar.FiniteGrid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two coordinates of every node have the same denominator 2k.
Scale the integer identity once by its reciprocal. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Unfixed CatLocal.Approx FiniteRoutes
open scoped Classical
namespace InsertRows.Uniform.Regular
open InsertRows.Uniform.Lattice
variable {K : Type} [Field K] {G : Filter (Row K)}

theorem grid_gram (h : Regular G)
    (upper : Weighted G length)
    (k : ℕ) (hk : 0 < k) (a b : ↥(grid k)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in G, |metric w a b ^ 2 - gram (metric w) a b| ≤ ε := by
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
  let x := pt (1,0)
  let y := pt (0,1)
  let i : ℤ := (u.1.val:ℤ) - v.1.val
  let j : ℤ := (v.2.val:ℤ) - u.2.val
  let t : ℝ := 1 / (2*k)
  have pos : 0 < t := by unfold t; positivity
  have dx : (node k u).1 - (node k v).1 = t*i := by
    simp only [node,t,i,Int.cast_sub,Int.cast_natCast]
    ring
  have dy : (node k u).2 - (node k v).2 = -(t*j) := by
    simp only [node,t,j,Int.cast_sub,Int.cast_natCast]
    ring
  have vec : pt (node k u) - pt (node k v) = t • disp x y i j := by
    apply (Function.LeftInverse.injective (show Function.LeftInverse pt pair from pt_pair))
    simp only [pair_sub,pair_smul,pair_pt,disp,x,y]
    ext <;> simp [dx,dy]
  have step := integers upper h.length_scale x y i j
  filter_upwards [step (ε/t^2) (by positivity),h.shift (pt (node k u)) (pt (node k v)),
    h.shift x y,h.length_scale (disp x y i j) t] with w errBound shiftXY shiftBase scale
  have bound := (le_div_iff₀' (sq_pos_of_pos pos)).mp errBound
  rw [←abs_of_pos (sq_pos_of_pos pos),←abs_mul] at bound
  have first : metric w (0,0) (1,0) = length w x := by
    unfold metric Distance.pull
    rw [show pt (0,0) = 0 from pt_zero];rfl
  have second : metric w (0,0) (0,1) = length w y := by
    unfold metric Distance.pull
    rw [show pt (0,0) = 0 from pt_zero];rfl
  change |metric w (node k u) (node k v)^2 - gram (metric w) (node k u) (node k v)| ≤ ε
  change metric w (1,0) (0,1) = length w (x-y) at shiftBase
  change metric w (node k u) (node k v) = _ at shiftXY
  simp only [gram,first,second,shiftBase,shiftXY,vec,scale,abs_of_pos pos,dx,dy]
  convert bound using 2
  unfold err
  ring
end InsertRows.Uniform.Regular
end
