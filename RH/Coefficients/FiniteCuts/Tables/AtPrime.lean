module
public import RH.Coefficients.FiniteCuts.Tables.Task
public import RH.Digits.Arithmetic.Residue

/-! Finite arithmetic on the integer signals. All estimates in a calculation
refer to one strip and use one list of row entries. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose Primes NumberField IsLocalRing
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open Activation Planar Tables

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {E : Type} [Fintype E] [Encodable E] {S : Sensors (𝓞 K) E} {v : FinPlace K}
    {ρ ℓ : ℝ} {rows : RowSet E (𝓞 K)} {m : ℕ} {x y : E → 𝓞 K} {F H : Set Plane}

theorem beta_unit (qsmall : Q.q < v.resPrime.val) (r : ℕ) :
    IsUnit (v.toWhole (Q.β r)) := by
  have hn : (Q.q : ResidueField v.whole) ≠ 0 := by
    rw [← map_natCast (residue v.whole), Ne, v.residue_nat_zero]
    exact Nat.not_dvd_of_pos_of_lt Q.prime_q.pos qsmall
  rw [← residue_ne_zero_iff_isUnit]
  apply ne_zero_of_dvd_ne_zero (pow_ne_zero r hn)
  let t := (residue v.whole).comp v.toWhole
  rw [← Nat.cast_pow, ← map_natCast t]
  exact map_dvd t (Q.β_dvd_of_red_eq_zero (by rw [map_natCast, ZMod.natCast_self]))

namespace readAt

def dummy (_ : Unit) : Scene.Line := ⟨0,0,le_rfl⟩
def output (S : Sensors (𝓞 K) E) (rows : RowSet E (𝓞 K))
    (v : FinPlace K) (ℓ ρ : ℝ) (m : ℕ) :=
  (job (entries S rows v m) ℓ ρ).data m dummy

def cast (v : FinPlace K) (E : Type) : (E → 𝓞 K) →+* Form v.whole E :=
  MvPolynomial.C.comp (v.toWhole.compLeft E)

theorem launch : readAt S rows v ℓ ρ m m x F ↔
    inside (output S rows v ℓ ρ m) m (cast v E x) F :=
  (job (entries S rows v m) ℓ ρ).exchange dummy le_rfl

omit [Fintype E] [Encodable E] in
lemma mono (h : readAt S rows v ℓ ρ m m x F) (k : F ⊆ H) :
    readAt S rows v ℓ ρ m m x H := Test.mono h k

lemma zero : readAt S rows v ℓ ρ m m 0 F := by
  rw [launch,map_zero]
  exact inside.zero _ _ _

lemma add (hx : readAt S rows v ℓ ρ m m x F) (hy : readAt S rows v ℓ ρ m m y F) :
    readAt S rows v ℓ ρ m m (x+y) F := by
  rw [launch,map_add]
  exact ((launch.mp hx).add (launch.mp hy)).mono (union_subset le_rfl le_rfl)

lemma smul (hx : readAt S rows v ℓ ρ m m x F) (c : 𝓞 K) :
    readAt S rows v ℓ ρ m m (c • x) F := by
  have eq : cast v E (c • x) = (v.toWhole c) • cast v E x := by
    have e : v.toWhole.compLeft E (c • x) = v.toWhole c • (v.toWhole.compLeft E x) :=
      funext fun i => map_mul v.toWhole c (x i)
    unfold cast
    rw [RingHom.comp_apply,e]
    exact map_smul (IsScalarTower.toAlgHom v.whole (E → v.whole) (Form v.whole E)) _ _
  rw [launch,eq]
  exact (launch.mp hx).smul _

lemma sub (hx : readAt S rows v ℓ ρ m m x F) (hy : readAt S rows v ℓ ρ m m y F) :
    readAt S rows v ℓ ρ m m (x-y) F := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hx.add (hy.smul (-1))

lemma sum {I : Type} {J : Finset I} {f : I → E → 𝓞 K}
    (h : ∀ j ∈ J, readAt S rows v ℓ ρ m m (f j) F) :
    readAt S rows v ℓ ρ m m (∑ j ∈ J, f j) F := by
  induction J using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma meet (h : readAt S rows v ℓ ρ m m x F) (k : readAt S rows v ℓ ρ m m x H) :
    readAt S rows v ℓ ρ m m x (F ∩ H) :=
  launch.mpr ((launch.mp h).meet (launch.mp k))

lemma mul {B : Set Plane} (h : readAt S rows v ℓ ρ m m x F) (k : readAt S rows v ℓ ρ m m y H)
    (good : ∀ u ∈ F, ∀ w ∈ H, u+w ∈ B) :
    readAt S rows v ℓ ρ m m (x*y) B := by
  rw [launch,map_mul]
  refine ((launch.mp h).carry (launch.mp k)).mono ?_
  rintro _ ⟨u,w,rfl,a,b,_⟩
  exact good u a w b

end readAt


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
