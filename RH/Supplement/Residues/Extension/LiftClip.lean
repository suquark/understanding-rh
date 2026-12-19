module
public import RH.Supplement.Residues.Extension.LiftExtend

/-! Exact upper bounds on every lift, preserving the requested global
columns and any specified finite system of local laws to the given accuracy. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

variable {p : ℕ} [Fact p.Prime]

def source : Reading ⊕ Lift p → RawCode
  | .inl i => Issue.raw i
  | .inr b => b.code

def shrink (a u : Amount) : Amount := Amount.zero.larger (u.add (a.scale (-1)))

theorem shrink_ok {x a u : Amount} (pos : 0 < a.val)
    (nn : 0 ≤ x.val) (lo : 0 - u.val ≤ a.val) (hi : u.val - x.val ≤ a.val) :
    (shrink a u).val ≤ x.val ∧ |(shrink a u).val - u.val| ≤ a.val := by
  rw [shrink,Amount.val_larger,Amount.val_zero,Amount.val_add,Amount.val_scale]
  norm_num only [Rat.cast_neg,Rat.cast_one]
  rw [abs_le]
  refine ⟨max_le nn (by linarith),?_,?_⟩
  · linarith [le_max_right (0:ℝ) (u.val + -1 * a.val)]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)

variable (l : List RawCode) (t : Request p) (e : Amount) (x : Reading → Amount)

def support := l ++ t.vars.map source
def rules := request (support l t) t
def obstruction := reject (rules l t) (tiny t e)
def before := assign (rules l t) (tiny t e) x
def offer (b : Lift p) := shrink (tiny t e) (before l t e x b)

theorem uniform_offer : uniform (offer l t e x) := by
  intro a b h
  unfold offer before
  rw [identical _ _ _ h]

def nonnegative (x : Reading → Amount) : Prop :=
  ∀ c, 0 ≤ (x (.inl c)).val

theorem positive (g : GroundInput) (v : List Amount) :
    nonnegative (Claim.entry g v) := by
  intro c
  change 0 ≤ (Amount.zero.larger _).val
  rw [Amount.val_larger,Amount.val_zero]
  exact le_max_left ..

theorem assigned (he : 0 < e.val) (hx : nonnegative x)
    (ok : ¬ (obstruction l t e).holds 0 (read x)) :
    (∀ b : Lift p, b.code ∈ support l t →
      (offer l t e x b).val ≤ (x (.inl b.code)).val) ∧
    t.holds e.val (Sum.elim (read x) (read (offer l t e x))) := by
  have h : (rules l t).holds (tiny t e).val
      (Sum.elim (read x) (read (before l t e x))) := paid _ _ _ ok
  rw [rules,request,Test.holds,tariffs,Test.all_ok] at h
  have all (b : Lift p) (hb : b.code ∈ support l t) :
      (offer l t e x b).val ≤ (x (.inl b.code)).val ∧
      |(offer l t e x b).val - (before l t e x b).val| ≤ (tiny t e).val := by
    have ht := h.1 b (List.mem_filterMap.mpr ⟨_,hb,(Lift.get_ok ..).mpr rfl⟩)
    rw [price,Test.holds,Test.le_ok,Test.le_ok] at ht
    change Amount.zero.val - _ ≤ _ ∧ _ at ht
    rw [Amount.val_zero] at ht
    exact shrink_ok (tiny_pos _ he) (hx _) ht.1 ht.2
  refine ⟨fun b hb => (all b hb).1,local_control t he h.2 ?_⟩
  rintro (i|b) hmem
  · simp only [Sum.elim_inl,sub_self,abs_zero]
    exact (tiny_pos _ he).le
  · exact (all b (List.mem_append_right _ (List.mem_map_of_mem (f:=source) hmem))).2

end ExactPrice.Residue.Room
end
