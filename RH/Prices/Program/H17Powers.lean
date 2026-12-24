-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Program.H17Push
public import RH.Prices.WireGrid.Data.WireSale
public import RH.Prices.Height.Spec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Round the norm of each summand outwards. Keep the complete binary
sum, including small terms. The exponent of a product is additive. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch Certified.Kit.LocalSheet
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth.LeafCut
variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}
  {A : Type} [Fintype A] (v : FinPlace K) (L : Layout S A)

/-- Shift every exponent by the same number b of bits at this place. -/
def series (b : ℤ) : Tree (A → K) → GradedSum K A
  | .leaf a => .atom a (⌈signed v (Raw.of L a).obj / log 2⌉ - b)
  | .join l r => .join (series b l) (series b r)

lemma value_series (b : ℤ) (u : Tree (A → K)) :
    (series v L b u).value = value u := by
  induction u with
  | leaf a => rfl
  | join l r hl hr => simp only [series,GradedSum.value,value,hl,hr]

variable [TensorHeight.Rows K]

lemma fits (t : TensorHeight.Row K) (b : ℤ) (u : Tree (A → K)) :
    (series t.val L b u).Fits (.inl t) (b:ℝ) := by
  induction u with
  | join l r hl hr => exact ⟨⟨_,rfl⟩,hl,hr⟩
  | leaf a =>
    by_cases ha : a = 0
    · subst a; exact LocalBound.zero
    intro x
    let C := signed t.val (Raw.of L a).obj / log 2
    have high : signed t.val (Raw.of L a).obj ≤ ((b:ℝ)+((⌈C⌉-b:ℤ):ℝ)) * log 2 := by
      rw [←div_le_iff₀ HeightCount.log_pos,Int.cast_sub,add_sub_cancel]
      exact Int.le_ceil C
    apply ((t.val.abv_le_step_zpow_iff _ _).mpr (reading_le t.val L ha x)).trans
    apply (Real.log_le_log_iff (zpow_pos t.val.step_pos _) (by positivity)).mp
    rw [Real.log_zpow,Real.log_rpow (by norm_num : (0:ℝ)<2)]
    exact high

omit [TensorHeight.Rows K] [NumberField K] in
lemma bundle (Z : Kit K) {a : A → K} (ha : a ≠ 0) (d : ℕ) :
    ∀ᶠ p in Coupling.basic Z, p (Obj.map Subtype.val (WireTicket.entry L a d)) =
      p (Obj.map Subtype.val (Raw.of L a).obj) + (d:ℝ) * p (Width.tag K S Bool) := by
  let y := Obj.map Subtype.val (Raw.of L a).obj
  let D := Width.tag K S Bool
  have ny : y ≠ 0 := (Obj.map_eq_zero _ _).not.mpr (fun h => ha (Raw.obj_zero.mp h))
  have nd : D ≠ 0 := Raw.label_ne _ _ _
  have add : ∀ᶠ p in Coupling.basic Z, p (y*D^d) = p y + p (D^d) := by
    refine ⟨∅,fun s _ r => ?_⟩
    simp only [Set.mem_ofPred_eq,Function.comp_apply,map_mul]
    exact r.mul ((Obj.map_eq_zero _ _).not.mpr ny) ((Obj.map_eq_zero _ _).not.mpr (pow_ne_zero d nd))
  filter_upwards [add,Coupling.power Z d nd] with p h e
  rw [WireTicket.entry,map_mul,map_pow,←Raw.map_obj (r:=Raw.label K id Bool),Raw.map_label]
  exact h.trans (congrArg (p y + ·) e)

omit [TensorHeight.Rows K] in
/-- One independent bound for each leaf with all its common labels.
Rounding a norm up costs at most one bit, regardless of tree depth. -/
theorem prices (Z : Kit K) (r : ℚ) (hr : 0 < r) (M k : ℕ)
    (room : 4 ≤ (r:ℝ)*M) (j : ℕ) (u : Tree (A → K)) (d : ℕ) :
    ∀ᶠ p in Coupling.basic Z, ∀ b : ℝ,
      paid v L (fun x => p x / r) b u →
      b + d * price S (fun x => p x / r) + k * log 2 ≤
        ((j:ℝ)+1) / r * log 2 →
      ∀ y ∈ WireTicket.quotes L r (j-1) (series v L ((M:ℤ)+2-k) u) d,
        p (Obj.map Subtype.val y.1) + 1/2 ≤ (y.2:ℝ) := by
  induction u generalizing d with
  | join l t hl ht =>
    filter_upwards [hl (d+1),ht (d+1)] with p left right b cost size y mem
    rw [series,WireTicket.quotes,Finset.mem_union] at mem
    have ok : b-price S (fun x => p x/r) +
        (↑(d+1:ℕ):ℝ)*price S (fun x => p x/r) + k*log 2 ≤ ((j:ℝ)+1)/r*log 2 := by
      rw [Nat.cast_succ]; linarith only [size]
    exact mem.elim (left _ cost.1 ok y) (right _ cost.2 ok y)
  | leaf a =>
    by_cases ha : a = 0
    · exact Eventually.of_forall fun p _ _ _ _ H => by simp [series,WireTicket.quotes,ha] at H
    filter_upwards [bundle L Z ha d] with p eq b cost size y mem
    rw [series,WireTicket.quotes,ite_eq_right ha,Finset.mem_singleton] at mem
    subst y
    let Y := (Raw.of L a).obj
    let C := signed v Y / log 2
    let P := p (Obj.map Subtype.val Y) + (d:ℝ)*p (Width.tag K S Bool)
    have pos : 0 < (r:ℝ) := Rat.cast_pos.mpr hr
    have bound : (P/r + C + k) * log 2 ≤ ((j:ℝ)+1)/r * log 2 := by
      have pay := cost ha
      unfold P C Y
      rw [add_mul,add_mul,div_mul_cancel₀ _ HeightCount.log_pos.ne',add_div,mul_div_assoc]
      unfold height at pay
      unfold price at size
      linarith only [size,pay]
    have upper := le_of_mul_le_mul_right bound HeightCount.log_pos
    rw [le_div_iff₀ pos,add_mul,add_mul,div_mul_cancel₀ _ pos.ne'] at upper
    change p (Obj.map Subtype.val (WireTicket.entry L a d)) + 1/2 ≤
      (((j:ℚ)-1-1-r*(⌈C⌉-((M:ℤ)+2-k):ℤ):ℚ):ℝ)
    rw [eq]
    push_cast
    change P + 1/2 ≤ _
    linarith only [room,upper,mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one C).le pos.le,pos]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth.LeafCut
end
