module
public import RH.Geometry.Sharing.Polygon.Coefficient
public import RH.Prices.Rules.Basic
public import RH.Coefficients.Family.SectorFamilyFee
public import RH.Coefficients.Grading.SectorFamilyProduct
public import RH.Prices.Views.Restrictions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from a single polynomial identity to local maps on a tensor power.
A term is indexed by the total exponent at each site. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope PriceDescent Window
open Filter Topology Real
open scoped Classical RealInnerProductSpace
namespace PlanarPrice
open Polynomial Certified.RationalRead.LocalBound.FiniteDemand

variable {E I J K : Type} [Field K] [Finite E] [Fintype I] [Fintype J] [Nonempty J]
    {V : View Plane E} {s : Finset Plane}
    {Ω : Type*} {G : Filter Ω}
    {w : I → J → E → ℕ} {c : J → K[X]} {d n B : ℕ}

abbrev letter (s : Finset Plane) (J : Type) := View.copies s (id : J → J)

abbrev PPrice (K : Type) [Field K] (G : Filter Ω) := Family G (trivAV K) (id : Plane → Plane)

theorem letter_live (K : Type) [Field K] (J : Type) [Fintype J] [Nonempty J]
    (hs : s.Nonempty) : (letter s J).expand (1 : J → K) ≠ 0 := by
  obtain ⟨a,ha⟩ := hs
  have h : (letter s J).Separates := fun _ _ f => f a ha
  exact mt (h.expand_eq_zero _).mp one_ne_zero

theorem scale_sum {X Y : Type} [Finite X] [Fintype Y] {A : View Plane X}
    {W : View Plane Y} (T : X → K) (f : X × Y → K)
    (hf : (A.prod W).Pure f) :
    (A.prod W).IRes (Family.disc (trivAV_ultra K)) (tmul T 1)
      A (fun x => T x * ∑ y, f (x,y)) := by
  let U := Layout.subsingle Plane Unit
  let R := Family.disc (trivAV_ultra K)
  let a : K →+* R := RingHom.codRestrict (RingHom.id _) R (fun x => trivAV_le_one x)
  let k : (X × Y) × Unit → R := fun p => a (f p.1)
  have pure : ((A.prod W).prod U.view).Pure k :=
    (hf.hom a).pull (f:=Prod.fst) (fun _ _ _ h => h.1)
  have he : View.push (fun p : (X × Y) × Unit => p.1.1)
      (fun p => tmul T (1:Y → K) p.1 * (k p:K)) = fun x => T x * ∑ y, f (x,y) := by
    let := Fintype.ofFinite X
    funext x
    rw [View.push_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp [k,tmul,a,Finset.mul_sum]
    rfl
  rw [←he]
  exact (View.ires_append _ pure).trans (View.ires_push _ _ _ (fun _ _ _ h => h.1.1))

def part (T : E → K) (c : J → K[X]) (w : I → J → E → ℕ)
    (d : ℕ) (t : I → Fin (n*B+1)) (x : Fin n → E) : K :=
  tpow T n x * ∑ k, if total w k x = (fun i => (t i).val) then block c d k (fun i => (t i).val) else 0

omit [Nonempty J] [Finite E] in
lemma pieces {u : E → K} (T : E → K)
    (degree : ∀ x, (polynomial c w x).natDegree ≤ d)
    (value : ∀ x, (polynomial c w x).coeff d = u x)
    (width : ∀ i k x, w i k x ≤ B) (n : ℕ) :
    (∑ t : I → Fin (n*B+1), part T c w d t) = tpow (fun x => T x * u x) n := by
  classical
  funext x
  simp only [Finset.sum_apply,part,←Finset.mul_sum]
  rw [Finset.sum_comm]
  change _ = ∏ j, (T (x j)*u (x j))
  rw [Finset.prod_mul_distrib,recover degree value x]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have fit (i : I) : total w k x i < n*B+1 := by
    refine Nat.lt_succ_of_le ?_
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => width i (k j) (x j))).trans_eq
      (by simp)
  let t : I → Fin (n*B+1) := fun i => ⟨_,fit i⟩
  rw [Finset.sum_eq_single t]
  · exact ite_eq_left (show total w k x = (fun i => (t i).val) from rfl)
  · intro z _ h
    exact ite_eq_right (fun H => h (funext fun i => Fin.ext (congrFun H i).symm))
  · simp

omit [Nonempty J] in
theorem locality (hs : s.Nonempty) (T : E → K) (c : J → K[X]) (d : ℕ)
    (hold : ∀ i, ∃ p ∈ s, ∀ k, V.Has p (w i k)) (t : I → Fin (n*B+1)) :
    ((V.pow n).prod ((letter s J).pow n)).IRes (Family.disc (trivAV_ultra K))
      (tmul (tpow T n) (tpow (1:J → K) n)) (V.pow n) (part T c w d t) := by
  obtain ⟨p,hp⟩ := hs
  have one : tpow (1:J → K) n = 1 := by ext; simp [tpow]
  rw [one]
  let A := (V.pow n).prod ((letter s J).pow n)
  let test (z : (Fin n → E) × (Fin n → J)) := total w z.2 z.1 = (fun i => (t i).val)
  have eq (z) : (if test z then (1:K) else 0) =
      ∏ i, if total w z.2 z.1 i = (t i).val then (1:K) else 0 := by
    simp only [test,funext_iff, Finset.prod_ite_zero,Finset.prod_const_one,Finset.mem_univ,
      forall_const]
  refine scale_sum (A:=V.pow n) (W:=(letter s J).pow n) _ (fun z =>
    if test z then block c d z.2 (fun i => (t i).val) else 0) ?_
  have pu : A.Pure (fun z => if test z then (1:K) else 0) := by
    simp_rw [eq]
    refine View.pure_prod fun i _ => ?_
    obtain ⟨a,ha,locality⟩ := hold i
    apply View.Has.pure (s:=a)
    intro z z' h
    have e : z.2=z'.2 := funext fun j => (h.2 j) ha
    have step : total w z.2 z.1 i = total w z'.2 z'.1 i := by
      rw [e]
      exact Finset.sum_congr rfl fun j _ => locality (z'.2 j) (h.1 j)
    simp only [step]
  have pv : A.Pure (fun z => block c d z.2 (fun i => (t i).val)) := by
    apply View.Has.pure (s:=p)
    intro z z' h
    have e : z.2=z'.2 := funext fun j => (h.2 j) hp
    simp only [e]
  exact (pu.mul pv).congr fun z => by split <;> simp

end PlanarPrice
end
