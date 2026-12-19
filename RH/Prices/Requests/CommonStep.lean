module
public import RH.Prices.Requests.PairStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
namespace Certified.Kit.LocalSheet
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {rate : I → I → ℝ}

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
  refine ⟨Y,inferInstance,L',tpow T n ∘ e.symm,n*u,hi,?_,fun z => ?_⟩
  · intro eq
    have z : tpow T n = 0 := by funext j; simpa using congrFun eq (e j)
    exact pow_ne_zero n (nz z₀) ((Raw.power_obj _ _).symm.trans (Raw.obj_zero.mpr z))
  · filter_upwards [r.power (placed L z) hT n,hf z] with w power value
    rw [← r.comap _ e,← he]
    rw [power,value,Nat.cast_mul,mul_add,← mul_assoc]

lemma bound (f : Pose.Cost Ω I J) (h : r.Billable f) (z) :
    ∃ M, ∀ᶠ w in G, |f z w| ≤ M := by
  obtain ⟨D,_,L,T,k,u,hk,ht,hf⟩ := h
  obtain ⟨C,cap⟩ := r.bounded (placed L z) ht
  refine ⟨(C+|u|)/k,?_⟩
  filter_upwards [cap,hf z] with w up eq
  rw [eq] at up
  rw [le_div_iff₀ hk,mul_comm,← abs_of_pos hk,← abs_mul,abs_le]
  constructor <;> linarith only [abs_le.mp up,le_abs_self u,neg_le_abs u]

lemma upper {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (p q z : J → I) (hz : ∀ i, Pose.Between (rate) (p i) (q i) (z i) t)
    (s : Finset J) (static : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (L : Layout J Y) (T : Y → K) (ne : T ≠ 0) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in G, r.money (L.map z) T w ≤
      (1-t)*r.money (L.map p) T w + t*r.money (L.map q) T w + ε := by
  let f := fun (a : J → I) => r.money (L.map a) T
  have h : r.Billable f := by
    refine ⟨Y,inferInstance,L.map Sum.inr,T,1,0,by norm_num,ne,fun a => ?_⟩
    exact Eventually.of_forall fun w => by
      simp [f,placed,← Layout.map_comp,Function.comp_def]
  exact r.prepare.joint r.self r.comm r.bound s ht hz static h pos

end Quotation
end Certified.Kit.LocalSheet
end
