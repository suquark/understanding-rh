module
public import RH.Prices.Places.Correction.WElim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open scoped Classical
open Filter
variable {X Ω : Type*}

variable (i : X) (s : Finset (Line X))
    {x y : X → ℝ} {δ η : ℝ}

def budget := 1 + ∑ f ∈ s, (|(f.slope i)⁻¹| + (f.root i).size)

lemma at_least : 1 ≤ budget i s :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (Line.size_nn _))

lemma pos : 0 < budget i s := zero_lt_one.trans_le (at_least i s)

lemma bound {f : Line X} (h : f ∈ s) :
    |(f.slope i)⁻¹| ≤ budget i s ∧ (f.root i).size ≤ budget i s := by
  have a : |(f.slope i)⁻¹| + (f.root i).size ≤ budget i s :=
    (Finset.single_le_sum (f:=fun g : Line X => |(g.slope i)⁻¹| + (g.root i).size)
      (fun _ _ => add_nonneg (abs_nonneg _) (Line.size_nn _)) h).trans
        (le_add_of_nonneg_left zero_le_one)
  exact ⟨(le_add_of_nonneg_right (Line.size_nn _)).trans a,
    (le_add_of_nonneg_left (abs_nonneg _)).trans a⟩

lemma room (ok : Fits s x δ) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (near : ∀ j, |y j-x j| ≤ η) :
    (∀ l ∈ lows i s, l.val y ≤ x i + budget i s * (δ+η)) ∧
    (∀ u ∈ highs i s, x i - budget i s * (δ+η) ≤ u.val y) := by
  have paid (f : Line X) (h : f ∈ s) :
      |(f.root i).val y-(f.root i).val x| ≤ budget i s * η :=
    ((f.root i).limited near).trans (mul_le_mul_of_nonneg_right (bound i s h).2 he)
  constructor
  · intro l hl
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨h,r⟩ := Finset.mem_filter.mp hf
    have a := (abs_le.mp (paid f h)).2
    rw [Line.root_val _ x] at a
    have b := (mul_le_mul_of_nonneg_left (ok f h) (abs_nonneg (f.slope i)⁻¹)).trans
      (mul_le_mul_of_nonneg_right (bound i s h).1 hd)
    rw [abs_of_neg (inv_lt_zero.mpr r)] at b
    linarith only [a,b]
  intro u hu
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨h,r⟩ := Finset.mem_filter.mp hf
  have a := (abs_le.mp (paid f h)).1
  rw [Line.root_val _ x] at a
  have b := (mul_le_mul_of_nonneg_left (ok f h) (abs_nonneg (f.slope i)⁻¹)).trans
      (mul_le_mul_of_nonneg_right (bound i s h).1 hd)
  rw [abs_of_pos (inv_pos.mpr r)] at b
  linarith only [a,b]

lemma drop (ok : Fits s x δ) (hd : 0 ≤ δ) :
    Fits (proj i s) x ((2*budget i s)*δ) := by
  rw [projection]
  constructor
  · intro f hf
    apply (ok f (Finset.mem_filter.mp hf).1).trans
    exact le_mul_of_one_le_left hd (by linarith only [at_least i s])
  intro l hl u hu
  obtain ⟨a,b⟩ := room i s ok hd le_rfl (y:=x) (by simp)
  linarith only [a l hl,b u hu]

lemma recover (ok : Fits s x δ) (hd : 0 ≤ δ) (he : 0 ≤ η) (near : ∀ j, |y j-x j| ≤ η)
    (works : Fits (proj i s) y 0) :
    ∃ z, Fits s z 0 ∧ ∀ j, |z j-x j| ≤ budget i s * (δ+η) := by
  obtain ⟨a,b⟩ := room i s ok hd he near
  obtain ⟨p,q⟩ := (projection i s).mp works
  let r := budget i s * (δ+η)
  let C := insert (x i-r) ((lows i s).image (Line.val y))
  have ready : C.Nonempty := Finset.insert_nonempty ..
  let t := C.max' ready
  have top (u : ℝ) (low : x i-r ≤ u) (up : ∀ l ∈ lows i s, l.val y ≤ u) : t ≤ u := by
    apply Finset.max'_le
    intro a ha
    rcases Finset.mem_insert.mp ha with h|h
    · exact h.symm ▸ low
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
    exact up l hl
  refine ⟨Function.update y i t,(endpoints i s).mpr ⟨p,fun l hl =>
    Finset.le_max' C _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl)),fun u hu =>
      top _ (b u hu) (fun l hl => sub_nonpos.mp (q l hl u hu))⟩,?_⟩
  intro j
  by_cases e : j = i
  · subst j
    rw [Function.update_self,abs_le]
    have nn : 0 ≤ r := mul_nonneg (pos i s).le (add_nonneg hd he)
    have l : x i-r ≤ t := Finset.le_max' C _ (Finset.mem_insert_self ..)
    have h := top (x i+r) (by linarith only [nn]) a
    change -r ≤ t - x i ∧ t - x i ≤ r
    constructor <;> linarith only [l,h]
  rw [Function.update_of_ne e]
  exact (near j).trans ((le_add_of_nonneg_left hd).trans
    (le_mul_of_one_le_left (add_nonneg hd he) (at_least i s)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
