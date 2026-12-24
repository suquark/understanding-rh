import RH.Geometry.Reflection.Lanes.ReadTranslate
import RH.Geometry.Reflection.Lanes.CommMatrix

/-! Each block lists the vectors whose coordinate sum is one. Thus
v ↦ v + (∑ i, v i) g is a linear map that gives the translation by g
on every row used in a block. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror TensorRate
open PriceDescent.Window Filter Real LocalMirror.IceLane Twist Equiv
open scoped Classical
noncomputable section
namespace BinaryExplicit.DirectList
open Comm (H v)
variable {X : Type} [Fintype X] (a : X)

abbrev Face (_a : X) := {b : H X // Comm.mass b = 1}

def oddRows : Comm.Half X ≃ Face a where
  toFun u := ⟨Comm.turn a u.val, by simpa [u.property] using Comm.toggle a u.val⟩
  invFun u := ⟨Comm.turn a u.val, by
    have e := Comm.toggle a u.val
    rw [u.property] at e
    exact add_right_cancel (e.trans (zero_add _).symm)⟩
  left_inv u := Subtype.ext (Comm.twice a u.val)
  right_inv u := Subtype.ext (Comm.twice a u.val)

instance faceNonempty : Nonempty (Face a) := (inferInstance : Nonempty (Comm.Half X)).map (oddRows a)

def row (a : X) (b : Face a) : X → K := v b.val

private def toggle (y : Perm (Face a)) (x : Face a → H X) (i : Face a) (j : X) :=
  xor (x i j) ((y i).val j)

def shift (y : Perm (Face a)) : Perm (Face a → H X) where
  toFun := toggle a y
  invFun := toggle a y
  left_inv x := by ext; simp [toggle]
  right_inv x := by ext; simp [toggle]

lemma shift_inj (x : Face a → H X) :
    Function.Injective (fun y => shift a y x) := by
  intro y z e
  ext i j
  have h : xor (x i j) ((y i).val j) = xor (x i j) ((z i).val j) :=
    congrFun (congrFun e i) j
  simpa using congrArg (xor (x i j)) h

def matrix (g : H X) (i j : X) : K :=
  (if i = j then 1 else 0) + v g j

lemma one_slot (x : Face a → H X) (y : Perm (Face a)) (b : Face a) (j : X) :
    ∑ i, row a (y b) i * matrix (shift a y x b) i j = v (x b) j := by
  simp only [matrix,mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rw [← Finset.sum_mul]
  change v (y b).val j + Comm.mass (y b).val * v (toggle a y x b) j = _
  rw [(y b).property,one_mul]
  cases hx : x b j <;> cases hy : (y b).val j <;> simp [toggle,v,hx,hy]
  decide

def productMatrix (g : Face a → H X) (i j : Face a → X) : K :=
  ∏ b, matrix (g b) (i b) (j b)

abbrev orders (I : Type) (y : Perm I) (i : I) := y i

theorem shifted (x : Face a → H X) (y : Perm (Face a)) (j : Face a → X) :
    ∑ i, expand (row a) (orders (Face a)) y i * productMatrix a (shift a y x) i j =
      expand v id x j := by
  simp only [expand,tpi_apply,id_eq,orders,productMatrix,← Finset.prod_mul_distrib]
  simp_rw [← one_slot a x y _ (j _)]
  exact (Fintype.prod_sum (fun (b : Face a) (i : X) => row a (y b) i * matrix (shift a y x b) i (j b))).symm

theorem face_price {Ω : Type*} {G : Filter Ω} (J : Ice G K) (Q : Plane)
    {I S : Finset Plane} (hi : 0 ∈ I) (sub : I ⊆ S) :
    ∀ᶠ u in G, Fintype.card (Face a) * J.score u (cv Q I (v (X:=X))) +
        Flat.width (insert Q S) * bits (Perm (Face a)) ≤
      J.score u (cv Q S (expand (row a) (orders (Face a)))) +
        Flat.width (insert Q I) * bits (Face a → H X) := by
  have : Nonempty ↥I := ⟨⟨0,hi⟩⟩
  have nz : ∃ i : Face a → H X, expand v id i ≠ 0 := by
    refine ⟨fun _ _ => true,fun h => ?_⟩
    simpa [expand,v] using congrFun h (fun _ => a)
  have all := translate_price J Q hi sub _ _ nz (shift a) (shift_inj a) (productMatrix a) (shifted a)
  rw [cv_pow] at all
  filter_upwards [all,score_power J (cv Q I (v (X:=X))) (Fintype.card (Face a))] with u h e
  rwa [e] at h

end BinaryExplicit.DirectList
