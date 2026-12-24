module
public import RH.Digits.Residues.Access.DemandTapCopy
public import RH.Coefficients.Wires.FireMono
public import RH.Bounds.Lower.DemandIce
import RH.Coefficients.Sectors.Word
import RH.Coefficients.Sectors.Basic
import RH.Prices.Views.Restrictions
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open MvPolynomial Graded Filter
open scoped Classical
namespace UniformDigits.BinomialRead.Columns

variable {q : ℕ} [Fact q.Prime] {L I : Type} (T : Bose (ZMod q) L I)

/-- No monomial of degree below M in x changes after adding x^M. -/
private theorem low_coeff {M : ℕ} (x : I) (d : I →₀ ℕ) (h : d x < M)
    (p c : MvPolynomial I (ZMod q)) (n : ℕ) :
    AddMonoidAlgebra.coeff (p * (c + X x ^ M)^n) d = AddMonoidAlgebra.coeff (p * c^n) d := by
  have hd : (X x : MvPolynomial I (ZMod q))^M ∣ p*((c + X x ^ M)^n-c^n) := by
    apply dvd_mul_of_dvd_right
    have hdiv := sub_dvd_pow_sub_pow (c + X x ^ M) c n
    rw [show c + X x^M - c = X x ^ M by abel] at hdiv
    exact hdiv
  rw [mul_sub] at hd
  obtain ⟨r,hr⟩ := hd
  have hn : ¬ Finsupp.single x M ≤ d := fun hm => h.not_ge (by simpa using hm x)
  apply sub_eq_zero.mp
  rw [←coeff_sub,hr,X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right hn]

theorem tap_entry (x : I) (a : Pair) (z : Signal (ZMod q) L I) (M : ℕ) (t : ℝ)
    (l : L) (d : Deg I (T.I ⊕ Unit)) (h : d.1 x < M) :
    ((T.addTap a (z + Signal.var x ^ M)).graded t).coeff l d =
      ((T.addTap a z).graded t).coeff l d := by
  obtain ⟨⟨e,u⟩,rfl⟩ := (splitTap (X:=I) (I:=T.I)).symm.surjective d
  erw [Bose.graded_coeff,Bose.graded_coeff,splitTap_symm]
  dsimp only
  erw [powers_addTap,powers_addTap]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Signal.var_apply]
  exact low_coeff _ _ h _ _ _

theorem tap_sector (x : I) (a : Pair) (z : Signal (ZMod q) L I) (M : ℕ) (t : ℝ)
    (n : ℕ) (d : Deg I (T.I ⊕ Unit)) (h : d.1 x < M) :
    ((T.addTap a (z + Signal.var x ^ M)).graded t).sector n d =
      ((T.addTap a z).graded t).sector n d := by
  funext (b : (Fin n → L) × Word n d)
  refine Finset.prod_congr rfl (fun i _ => tap_entry T x a z M t (b.1 i) (b.2 i) ?_)
  exact lt_of_le_of_lt ((b.2.le i).1 x) h

variable {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod q)) [Finite L] [Finite I]

theorem grade_id (t : ℝ) :
    J.toFamily.bose (RingHom.id (ZMod q)) t T = J.toFamily.graded (T.graded t) := by
  have eq : T.map (RingHom.id (ZMod q)) = T := by
    cases T
    unfold Bose.map
    congr 1
    funext i l
    exact MvPolynomial.map_id _
  exact congrArg (fun A : Bose (ZMod q) L I => J.toFamily.graded (A.graded t)) eq

omit [Finite L] [Finite I] in
/-- Any power of a row sum exceeding every requested exponent
can be omitted after raising each variable to that power. -/
theorem omit_rows {ι : Type} (x : ι → I) (s : Finset ι)
    (a : Pair) (z : Signal (ZMod q) L I) (M : ℕ) (t : ℝ) (n : ℕ)
    (d : Deg I (T.I ⊕ Unit)) (h : ∀ i, d.1 i < M) :
    ((T.addTap a (z - ∑ j ∈ s, Signal.var (x j) ^ M)).graded t).sector n d =
    ((T.addTap a z).graded t).sector n d := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,sub_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm,←sub_sub]
    refine Eq.trans ?_ ih
    have hr := tap_sector T (x i) a (z - ∑ j ∈ s, Signal.var (x j) ^ M - Signal.var (x i) ^ M)
      M t n d (h _)
    rw [sub_add_cancel] at hr
    exact hr.symm

/-- It is enough to construct the label up to high row powers.
The chosen exponent may depend on the requested sector. -/
theorem truncated {ι : Type} [Fintype ι] (x : ι → I)
    (a : Pair) (z : Signal (ZMod q) L I) {t : ℝ}
    (h : ∀ k : ℕ, J.toFamily.bose (RingHom.id (ZMod q)) t
        (T.addTap a (z - ∑ i, Signal.var (x i) ^ (q^k))) ≤
      J.toFamily.bose (RingHom.id (ZMod q)) t T) :
    J.toFamily.bose (RingHom.id (ZMod q)) t (T.addTap a z) ≤
      J.toFamily.bose (RingHom.id (ZMod q)) t T := by
  rw [grade_id,grade_id]
  let A := (T.addTap a z).graded t
  change Costs G (J.toFamily.grade A) (J.toFamily.grade (T.graded t)) 0
  intro u ε he
  let _ := Fintype.ofFinite I
  let k := Finset.univ.sup u.val.2.1
  let y := z - ∑ i, (Signal.var (x i) : Signal (ZMod q) L I) ^ (q^k)
  let B := (T.addTap a y).graded t
  have same : B.sector u.val.1 u.val.2 = A.sector u.val.1 u.val.2 := by
    refine omit_rows T x Finset.univ a z (q^k) t _ _ (fun i => ?_)
    exact lt_of_le_of_lt (Finset.le_sup (f:=u.val.2.1) (Finset.mem_univ i))
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (Fact.out : q.Prime).two_le k))
  let w : B.LiveTest := ⟨u.val,u.property.1,by rw [same]; exact u.property.2⟩
  have free := h k
  rw [grade_id,grade_id] at free
  have eq : J.toFamily.grade A u = J.toFamily.grade B w := by
    funext b
    let Y := A.sectorView u.val.1 u.val.2
    exact congrArg (fun f => (J.toFamily.real Y.layout (Y.expand f) b + A.score u.val.2) /
      (u.val.1:ℝ)) same.symm
  rw [eq]
  exact (show Costs G (J.toFamily.grade B) (J.toFamily.grade (T.graded t)) 0 from free) w ε he

end UniformDigits.BinomialRead.Columns
end
