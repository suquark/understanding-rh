module
public import RH.Prices.Places.Correction.WLine
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Eliminate a coordinate with interval bounds. Keep both errors, the
    division of a violated row by its slope and the change in its endpoint
    when the remaining coordinates are corrected. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open scoped Classical
open Filter
variable {X Ω : Type*}

def Fits (s : Finset (Line X)) (x : X → ℝ) (δ : ℝ) := ∀ f ∈ s, f.val x ≤ δ

def Supported (s : Finset (Line X)) (t : Finset X) :=
  ∀ f ∈ s, ∀ i ∉ t, f.slope i = 0

def Line.root (i : X) (f : Line X) : Line X := .sub (.var i) (.mul (f.slope i)⁻¹ f)

lemma Line.root_val (f : Line X) (x : X → ℝ) (i : X) :
    (f.root i).val x = x i - (f.slope i)⁻¹ * f.val x := rfl

lemma Line.at_end (f : Line X) (x : X → ℝ) (i : X) {t : ℝ} (h : f.slope i ≠ 0) :
    f.val (Function.update x i t) = f.slope i * (t - (f.root i).val x) := by
  rw [move,root_val]
  field_simp
  ring

variable (i : X) (s : Finset (Line X))

def lows := (s.filter (fun f => f.slope i < 0)).image (Line.root i)
def highs := (s.filter (fun f => 0 < f.slope i)).image (Line.root i)
def flat := s.filter (fun f => f.slope i = 0)
def proj := flat i s ∪ ((lows i s) ×ˢ (highs i s)).image (fun z => z.1.sub z.2)

lemma projection {x : X → ℝ} {δ : ℝ} :
    Fits (proj i s) x δ ↔ Fits (flat i s) x δ ∧
    ∀ l ∈ lows i s, ∀ h ∈ highs i s, l.val x - h.val x ≤ δ := by
  simp only [Fits,proj,Finset.forall_mem_union,Finset.forall_mem_image,
    Prod.forall,Finset.mem_product,and_imp,Line.val]
  exact and_congr_right fun _ => ⟨fun a l hl u hu => a l u hl hu,fun a _ _ hl hu => a _ hl _ hu⟩

lemma endpoints {x : X → ℝ} {t : ℝ} :
    Fits s (Function.update x i t) 0 ↔ Fits (flat i s) x 0 ∧
    (∀ l ∈ lows i s, l.val x ≤ t) ∧ (∀ h ∈ highs i s, t ≤ h.val x) := by
  simp only [Fits,flat,lows,highs,Finset.forall_mem_image,Finset.mem_filter,and_imp]
  constructor
  · intro ok
    refine ⟨fun f hf e => ?_,fun f hf e => ?_,fun f hf e => ?_⟩
    · simpa only [Line.move,e,zero_mul,add_zero] using ok f hf
    · by_contra! bad
      have paid := ok f hf
      rw [Line.at_end _ _ _ e.ne] at paid
      exact (mul_pos_of_neg_of_neg e (sub_neg.mpr bad)).not_ge paid
    by_contra! bad
    have paid := ok f hf
    rw [Line.at_end _ _ _ e.ne'] at paid
    exact (mul_pos e (sub_pos.mpr bad)).not_ge paid
  rintro ⟨fix,lo,hi⟩ f hf
  rcases lt_trichotomy (f.slope i) 0 with h|h|h
  · rw [Line.at_end _ _ _ h.ne]
    exact mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr (lo hf h))
  · simpa only [Line.move,h,zero_mul,add_zero] using fix f hf h
  · rw [Line.at_end _ _ _ h.ne']
    exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (hi hf h))

lemma shrinking {t : Finset X} (bound : Supported s (insert i t)) :
    Supported (proj i s) t := by
  have van (f : Line X) (hf : f ∈ s) (hn : f.slope i ≠ 0)
      (j : X) (hj : j ∉ t) : (f.root i).slope j = 0 := by
    by_cases e : i = j
    · subst j; simp [Line.root,hn]
    simp [Line.root,e,bound f hf j (by simp [hj,Ne.symm e])]
  intro f hf j hj
  rcases Finset.mem_union.mp hf with a|b
  · obtain ⟨h,e⟩ := Finset.mem_filter.mp a
    by_cases eq : j = i
    · exact eq.symm ▸ e
    exact bound f h j (by simp [hj,eq])
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp b
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨g,h⟩ := Finset.mem_filter.mp hu
  obtain ⟨k,l⟩ := Finset.mem_filter.mp hv
  rw [Line.slope,van u g h.ne j hj,van v k l.ne' j hj,sub_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
