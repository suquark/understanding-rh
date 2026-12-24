module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Joint.Pull
public import RH.Prices.Joint.Coupled
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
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

variable {J : Type} {i : J} {a b : I} {k : ℕ} {c ε : ℝ} {u : Ω → ℝ}
  {f : Pose.Cost Ω I J} {z₀ : J → I}

def placed (L : Layout (I ⊕ J) Y) (z : J → I) := L.map (Sum.elim id z)

variable {L : Layout (I ⊕ J) Y}

omit [Finite Y] in
lemma placed_update (hi : Sum.inr i ∉ L.supp) (z : J → I) (b : I) :
    placed L (update z i b) = placed L z := by
  refine L.map_congr ?_
  rintro (x|j) hj
  · rfl
  · exact update_of_ne (fun (h : j = i) => hi (h ▸ hj)) ..

def Billable (f : Pose.Cost Ω I J) :=
  ∃ (Y : Type) (_ : Finite Y) (L : Layout (I ⊕ J) Y) (T : Y → K) (k : ℕ) (u : Ω → ℝ),
    0 < (k:ℝ) ∧ T ≠ 0 ∧ ∀ z, ∀ᶠ w in G, r.money (placed L z) T w = k * f z w + u w

def Funded (i : J) (A : Type) [Fintype A] (k : ℕ) (f : Pose.Cost Ω I J) :=
  ∃ (Y : Type) (_ : Finite Y) (L : Layout (I ⊕ J) Y) (T : A × Y → K) (u : Ω → ℝ),
    Sum.inr i ∉ L.supp ∧ T ≠ 0 ∧ ∀ z, ∀ᶠ w in G,
      r.money ((atom (z i) A).prod (placed L z)) T w = k * f z w + u w

variable [Fintype A] {T : A × Y → K} {U : (A × Y) × (R × R) → K}

lemma funded_billable (hk : 0 < (k : ℝ)) (h : r.Funded i A k f) : r.Billable f := by
  obtain ⟨Y,_,L,T,u,_,ht,hf⟩ := h
  refine ⟨_,inferInstance,(atom (.inr i) A).prod L,T,k,u,hk,ht,fun z => ?_⟩
  simpa only [placed,Layout.map_prod,Layout.map_atom,Sum.elim_inr] using hf z

lemma keep (hk : 0 < (k : ℝ)) (hT : T ≠ 0) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, ∀ᶠ w in G, r.money ((atom (z i) A).prod (placed L z)) T w = k * f z w + u w)
    (hc : HasCut v T U 1 (k*c))
    {goal : Ω → ℝ}
    (proceed : ∀ g, r.Funded i A k g → Pose.Pull G (rate) i a b c f g →
      ∀ᶠ w in G, g z₀ w ≤ goal w) :
    ∀ᶠ w in G, U ≠ 0 →
      k * (f z₀ w - ε) + u w + rate w a b * log (Nat.card R) + 3*r.σ ≤
      r.money (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U w →
      f z₀ w ≤ goal w + ε := by
  by_cases nz : U = 0
  · exact Eventually.of_forall fun _ hn => (hn nz).elim
  let L' (z : J → I) := ((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
  -- Each of the two endpoint moves and the diagram costs at most σ.
  -- Shift the whole comparison by their sum before invoking Pose.Pull.
  let u' w := u w + rate w a b * log (Nat.card R) + 3*r.σ
  let g z w := (r.money (L' z) U w - u' w) / k
  have hg z w : r.money (L' z) U w = k * g z w + u' w :=
    (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
  have funded : r.Funded i A k g := by
    let Z := L.prod (Layout.wire (.inl a) (.inl b) R)
    let e := (Equiv.prodAssoc A Y (R × R)).symm
    have hz (z : J → I) :
        (atom (z i) A).prod (placed Z z) = (L' z).comap e := by
      simp only [placed,Z,Layout.wire,Layout.map_prod,Layout.map_atom,Sum.elim_inl,id_eq,L']
      ext;exact and_assoc.symm
    refine ⟨Y × R × R,inferInstance,Z,U ∘ e,u',?_,?_,fun z => ?_⟩
    · intro h
      rcases (Layout.supp_prod ..) h with h|h
      · exact hi h
      · rcases (Layout.supp_prod ..) h with h|h <;>
          simpa using (Layout.supp_atom ..) h
    · exact fun eq => nz (by funext j; simpa using congrFun eq (e.symm j))
    · refine Eventually.of_forall fun w => ?_
      rw [hz,r.comap,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,hg]
  have pulls : Pose.Pull G (rate) i a b c f g := by
    intro z t ht hbt
    have h₂ := hf (update z i b)
    rw [placed_update hi, update_self] at h₂
    filter_upwards [r.pull (placed L z) hT nz hc ht.2 hbt,hf z,h₂] with w h₁ hf₁ hf₂
    dsimp only at h₁
    rw [hf₁, hf₂] at h₁
    have := hg z w
    unfold L' u' at this
    constructor <;> apply (mul_le_mul_iff_right₀ hk).mp <;> linarith only [h₁.1,h₁.2,this]
  filter_upwards [proceed g funded pulls] with w hw' _ he
  apply (mul_le_mul_iff_right₀ hk).mp
  have := hg z₀ w
  unfold L' u' at this
  linarith only [he,this,mul_le_mul_of_nonneg_left hw' hk.le]

lemma pull_self [Nonempty A] (hk : 0 < (k : ℝ)) (hT : T ≠ 0) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, ∀ᶠ w in G, r.money ((atom (z i) A).prod (placed L z)) T w = k * f z w + u w)
    (hc : log (Nat.card A) ≤ k*c) :
    r.σ ≤ k * ε → Pose.Pull G (rate) i a b c f (fun z w => f z w - ε) := by
  intro slack z t ht hx
  have h₂ := hf (update z i b)
  rw [placed_update hi, update_self] at h₂
  filter_upwards [r.via (placed L z) T hT b (z i),hf z,h₂,r.comm b (z i),hx,r.nn a b] with w h₁ hf₁ hf₂ symm hx nn
  have pos : 0 ≤ ε := nonneg_of_mul_nonneg_right (r.slack_nn.trans slack) hk
  refine ⟨sub_le_self _ pos,(mul_le_mul_iff_right₀ hk).mp ?_⟩
  rw [hf₁,hf₂,symm,hx.2] at h₁
  linarith only [h₁,slack,mul_le_mul_of_nonneg_left hc (mul_nonneg (sub_nonneg.mpr ht.2) nn)]

end Quotation
end Certified.Kit.LocalSheet.Dynamic
end
