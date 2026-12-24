import RH.Geometry.Reflection.Lanes.CommBase
import RH.Geometry.Reflection.Lanes.CommDirect
import RH.Geometry.Reflection.Twist.TwistControlled

/-! The foot and the tip keep their indices. Each other endpoint
applies an incidence matrix to its own copy of the binary word.
Only the endpoint receiving some j flips bit j. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror
open scoped Classical
noncomputable section
namespace BinaryExplicit.Comm
open Twist

variable {X : Type} [Fintype X] [DecidableEq X]

private def read (x : H X) (o : Option X) := o.elim x (fun j => turn j x)

private lemma two_arms (j : X) (f : Slots X → K) (c : K) :
    ∑ w, c * ((arm toA + arm toB : X × Slots X → K) (j,w)) * f w = c * (f (toA j) + f (toB j)) := by
  simp only [Pi.add_apply,arm,mul_add,add_mul,Finset.sum_add_distrib,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Fintype.sum_ite_eq]

/-- One restriction, with the same two endpoint maps for every pair of indices. -/
theorem direct (E Y : ℝ) (X : Type) [Fintype X] [DecidableEq X] :
    (cv (E • tip) (axis E) (v (X:=X)) * aux E Y X).Res (goal E Y X) := by
  let a : axis E := ⟨left E,by simp [axis]⟩
  let b : axis E := ⟨right E,by simp [axis]⟩
  let R := Layout.shared (ctr (axis E)) (H X)
  let src := ((Layout.atom (E • tip) X).prod R).prod (auxLayout E Y X)
  let dst := (Layout.wire (left E) (right E) (Half X)).prod (Layout.wire (foot Y) (E • tip) X)
  let extra := R.prod (endpoints E X)
  let L := dst.prod extra
  let pull (z : ((Half X × Half X) × X × X) × (↥(axis E) → H X) × Slots X) :=
    ((z.1.2.2,z.2.1),(z.1.2.1,z.2.2))
  have localize : L.Local src pull :=
    fun _ _ _ h => ⟨⟨h.1.2.2,h.2.1⟩,h.1.2.1,h.2.2⟩
  have A : L.At (left E) (fun z => inc (read (z.2.1 a) z.2.2.1) z.1.1.1.val) := by
    intro x y h
    dsimp only
    rw [h.2.1 a rfl,h.2.2.1 rfl,h.1.1.1 rfl]
  have B : L.At (right E) (fun z => inc z.1.1.2.val (read (z.2.1 b) z.2.2.2)) := by
    intro x y h
    dsimp only
    rw [h.2.1 b rfl,h.2.2.2 rfl,h.1.1.2 rfl]
  let T := tmul (tag ↥(axis E) (v (X:=X))) (arm toA + arm toB : X × Slots X → K)
  have step := Layout.res_pull_contract (M:=dst) (N:=extra) T localize (A.pure.mul B.pure)
  rw [cv,tagObj,aux,goal,← Raw.prod_obj,← Raw.prod_obj,Obj.res_obj]
  convert step using 1
  funext z
  rcases z with ⟨⟨s,t⟩,j,i⟩
  rw [Fintype.sum_prod_type]
  simp only [T,pull,tmul_apply,two_arms]
  simp only [tag,finsum_eq_sum_of_fintype,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  by_cases h : s = t <;> by_cases g : j = i <;>
    simpa only [wire,pass,read,toA,toB,Option.elim_some,Option.elim_none,h,g,↓reduceIte] using
      (single s t j i).symm

end BinaryExplicit.Comm
