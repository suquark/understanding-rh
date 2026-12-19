module
public import RH.Coefficients.FiniteCuts.Splitting.CutLaw
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Nat.Pairing
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.MvPolynomial.Variables

/-! A fixed table of formal cut variables. Each label times a monomial
has a right image with a strictly larger variable index. All ring and
linear identities hold before approximation or reduction modulo p. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Tables
open MvPolynomial Scene

variable {R L X J : Type} [CommRing R] [Fintype L] [Encodable L] [Encodable J]
    {T : Catalogue R L X} {p m a b : ℕ} {S U : Scene T}

abbrev Form (R L : Type) [CommRing R] := MvPolynomial ℕ (L → R)
abbrev Index (L : Type) := L × (ℕ →₀ ℕ)

def idOf (c : J) (i : Index L) :=
  Nat.pair (i.2.support.sup id) (Encodable.encode (c,i)) + 1

omit [Fintype L] in
theorem id_unique {c d : J} {i j : Index L} (h : idOf c i = idOf d j) :
    c = d ∧ i = j := by
  have e := (Nat.pair_eq_pair.mp (Nat.succ.inj h)).2
  exact Prod.mk.inj (Encodable.encode_injective e)

omit [Fintype L] in
theorem id_after (c : J) (i : Index L) {k : ℕ} (hk : k ∈ i.2.support) :
    k < idOf c i := by
  apply Nat.lt_succ_of_le
  exact (Finset.le_sup (f:=id) hk).trans (Nat.left_le_pair _ _)

def basis (R L : Type) [CommRing R] [Fintype L] : Module.Basis (Index L) R (Form R L) :=
  (Pi.basisFun R L).smulTower (basisMonomials ℕ (L → R))

def takeRight (R : Type) [CommRing R] (L : Type) [Fintype L] [Encodable L] (c : J) :
    Module.End R (Form R L) := (basis R L).constr R (fun i => MvPolynomial.X (idOf c i))

def takeLeft (R : Type) [CommRing R] (L : Type) [Fintype L] [Encodable L] (c : J) :
    Module.End R (Form R L) := LinearMap.id - takeRight R L c

theorem pieces (c : J) (z : Form R L) : takeLeft R L c z + takeRight R L c z = z :=
  sub_add_cancel _ _

theorem right_on_basis (c : J) (i : Index L) :
    takeRight R L c (basis R L i) = MvPolynomial.X (idOf c i) := by
  simp only [takeRight,Module.Basis.constr_basis]

theorem bounded (c : J) (i : Index L) {k : ℕ} (hk : k ∈ (basis R L i).vars) :
    k < idOf c i := by
  apply id_after
  simp only [basis, Module.Basis.smulTower_apply, coe_basisMonomials,
    MvPolynomial.smul_monomial,smul_eq_mul,mul_one] at hk
  by_cases h : Pi.basisFun R L i.1 = 0
  · simp [h] at hk
  · rwa [vars_monomial h] at hk

def coeffAt {S : Scene T} (q : S.I) : (L → R) →ₐ[R] Signal R q.1.M (S.Y q) where
  toFun x := Signal.C (x ∘ q.1.c)
  map_zero' := map_zero Signal.C
  map_one' := map_one Signal.C
  map_add' x y := map_add Signal.C (x ∘ q.1.c) (y ∘ q.1.c)
  map_mul' x y := map_mul Signal.C (x ∘ q.1.c) (y ∘ q.1.c)
  commutes' _ := rfl

omit [Fintype L] [Encodable L] in
@[simp] theorem coeffAt_apply {S : Scene T} (q : S.I) (x : L → R) :
    coeffAt q x = Signal.C (x ∘ q.1.c) := rfl

abbrev evaluate {S : Scene T} (z : ℕ → S.Val) (q : S.I) :
    Form R L →ₐ[R] Signal R q.1.M (S.Y q) :=
  MvPolynomial.aevalTower (coeffAt q) (fun k => z k q)

def valAt {S : Scene T} (z : ℕ → S.Val) (f : Form R L) : S.Val :=
  fun q => evaluate z q f

omit [Fintype L] [Encodable L]

theorem centered {z : ℕ → S.Val} (hz : ∀ k, center (z k)) (f : Form R L) :
    center (valAt z f) := by
  intro q
  change (S.V q).Taps (evaluate z q f) 0
  induction f using MvPolynomial.induction_on with
  | C x =>
    rw [evaluate,aevalTower_C]
    exact Taps.center _
  | add f g a b => rw [map_add]; exact a.add b
  | mul_X f k a =>
    rw [map_mul, evaluate,aevalTower_X]
    simpa using! Taps.mul (s:=0) (a:=0) (b:=0) a (hz k q)

theorem compatible {z : ℕ → S.Val} (h : Refines U S) (f : Form R L) :
    valAt (fun k => h.lift (z k)) f = h.lift (valAt z f) := by
  funext q
  change evaluate _ q f = Signal.rename (h.j q) (evaluate z (h.back q) f)
  induction f using MvPolynomial.induction_on with
  | C x => simp only [evaluate,aevalTower_C,coeffAt_apply,Signal.rename_C]
  | add f g a b => rw [map_add, a, b, map_add, map_add]
  | mul_X f k a =>
    rw [map_mul, a,map_mul,map_mul]
    simp only [evaluate, aevalTower_X,Refines.lift]

theorem same {z w : ℕ → S.Val} (f : Form R L) (h : ∀ k ∈ f.vars, z k = w k) :
    valAt z f = valAt w f := by
  funext q
  let g : (L → R) →+* Signal R q.1.M (S.Y q) := (coeffAt q).toRingHom
  change eval₂Hom g (fun k => z k q) f = eval₂Hom g (fun k => w k q) f
  apply eval₂Hom_congr' rfl _ rfl
  exact fun k hk _ => congrFun (h k hk) q

end Tables
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
