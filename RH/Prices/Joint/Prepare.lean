module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Joint.PairStep
public import RH.Tensor.Layout.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout

/-- Present a finite, nonempty layout splitting off the leg at `i`. -/
lemma exists_split {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (i : S) :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((atom i A).prod R).comap e := by
  classical
  let R := pi fun j : {j // j ≠ i} => atom j.val (L.Leg j)
  let e := L.legEquiv.trans (Equiv.piSplitAt i _)
  refine ⟨_, _, inferInstance, ?_, inferInstance, R, e, rfl, ?_, ?_⟩
  · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
  · rintro ⟨x,y,h⟩
    exact h fun j hij => (j.property hij.symm).elim
  · apply (local_equiv_iff _).mp
    exact Local.prod (L.at_coord i).local_atom (local_pi fun j => (L.at_coord j).local_atom)

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace Certified.Kit.LocalSheet.Dynamic
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {rate : Ω → I → I → ℝ}

namespace Quotation
variable (r : Quotation G v rate)
variable {A Y R : Type} [Finite Y] [Finite R]

variable {J : Type}
theorem prepare : Pose.Prepared G (rate) (r.Billable (J := J)) := by
  intro f hb i a b z₀
  obtain ⟨D,_,L,T,k,u,hk,hT,hf⟩ := hb
  have : Nonempty D := ⟨(Function.ne_iff.mp hT).choose⟩
  let C := r.loss + 4*r.σ
  refine ⟨C / k,?_⟩
  intro n hn
  have hn₀ : 0 < (n:ℝ) := by positivity
  let ε := (C / k)/n
  have hl : C ≤ ((n*k:ℕ):ℝ) * ε := by
    apply le_of_eq
    unfold ε
    rw [Nat.cast_mul]
    field_simp
  have hnk : 0 < ((n*k:ℕ):ℝ) := by rw [Nat.cast_mul]; exact mul_pos hn₀ hk
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := (L.pow n).exists_split (.inr i)
  have he z : (placed L z).pow n =
      ((atom (z i) A).prod (placed L' z)).comap e := by
    calc
      _ = placed (L.pow n) z := (Layout.map_pi ..).symm
      _ = _ := by rw [hL]; simp [placed]
  cases nonempty_fintype A
  refine ⟨r.Funded i A (n*k),?_,fun _ => r.funded_billable hnk,
    r.paired hnk hl⟩
  have nz z : (Raw.of (placed L z) T).obj ≠ 0 := Raw.obj_ne.mpr hT
  refine ⟨Y,inferInstance,L',tpow T n ∘ e.symm,fun w => n*u w,hi,?_,fun z => ?_⟩
  · intro eq
    have z : tpow T n = 0 := by funext j; simpa using congrFun eq (e j)
    exact pow_ne_zero n (nz z₀) ((Raw.power_obj _ _).symm.trans (Raw.obj_zero.mpr z))
  · filter_upwards [r.power (placed L z) hT n,hf z] with w power value
    rw [← r.comap _ e,← he]
    rw [power,value,Nat.cast_mul,mul_add,← mul_assoc]

/-- A different common auxiliary wire may have a different cost in
each row. Comparing two placements cancels the auxiliary cost. -/
lemma bound (f : Pose.Cost Ω I J) (h : r.Billable f) (x p : J → I) :
    ∃ M, ∀ᶠ w in G, |f x w - f p w| ≤ M := by
  obtain ⟨D,_,L,T,k,u,hk,ht,hf⟩ := h
  obtain ⟨A,cap⟩ := r.bounded (placed L x) ht
  obtain ⟨B,cup⟩ := r.bounded (placed L p) ht
  refine ⟨(A+B)/k,?_⟩
  filter_upwards [cap,cup,hf x,hf p] with w ha hb ex ep
  rw [ex] at ha
  rw [ep] at hb
  rw [le_div_iff₀ hk,mul_comm,← abs_of_pos hk,← abs_mul,abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb]

end Quotation
end Certified.Kit.LocalSheet.Dynamic
end
