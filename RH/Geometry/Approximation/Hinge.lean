module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Basic
public import RH.Geometry.Approximation.Potential

/-!
# Finite quotes for translated readings

Each hinge is quoted by the exact one-wire law. A quote for a sum
records an explicit construction and its cost. This does not presuppose
that two ways of forming the same function have the same cost.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Filter
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {p : Pair} {t : ℝ}

/-- The price of a displaced tap. -/
def wireQuote (t : ℝ) (p : Pair) : ℝ :=
  ‖p.site‖ * log (1 / (1 - exp (p.b / t / ‖p.site‖)))

lemma wireQuote_scale (t : ℝ) (p : Pair) {c : ℝ} (hc : 0 < c) :
    wireQuote t (c • p) = c * wireQuote t p := by
  have eq : c * p.b / t / (c * ‖p.site‖) = p.b / t / ‖p.site‖ := by
    rw [mul_div_assoc, mul_div_mul_left _ _ hc.ne']
  simp only [wireQuote, Pair.smul_site, Pair.smul_b, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc, eq, mul_assoc]

def quoteList (t : ℝ) (l : List Pair) : ℝ := (l.map (wireQuote t)).sum

@[simp] lemma quoteList_nil (t) : quoteList t [] = 0 := by simp [quoteList]
@[simp] lemma quoteList_cons (t) (d : Pair) (l : List Pair) :
    quoteList t (d :: l) = quoteList t l + wireQuote t d := by simp [quoteList, add_comm]
@[simp] lemma quoteList_append (t) (l m : List Pair) :
    quoteList t (l ++ m) = quoteList t l + quoteList t m := by simp [quoteList]

/-- The sum of hinges for a list. -/
def hinges (s : List Pair) : PL := (s.map fun p => p.pl⁺).sum

@[simp] theorem hinges_nil : hinges [] = 0 := by simp [hinges]

@[simp] theorem hinges_cons (p : Pair) (s : List Pair) :
    hinges (p :: s) = p.pl⁺ + hinges s := by simp [hinges]

@[simp] theorem hinges_append (s t : List Pair) :
    hinges (s ++ t) = hinges s + hinges t := by simp [hinges]

namespace BoseMeasure

/-- A finite sum of hinges with negative intercepts. -/
inductive IsSum : PL → Prop
| zero : IsSum 0
| hinge {p : Pair} : p.b < 0 → IsSum p.pl⁺
| add {f g} : IsSum f → IsSum g → IsSum (f + g)

namespace IsSum

variable {f : PL}

theorem of_list {s : List Pair} (h : ∀ p ∈ s, p.b < 0) : IsSum (hinges s) := by
  induction s with
  | nil => rw [hinges_nil]; exact zero
  | cons p s ih =>
    simp only [List.forall_mem_cons] at h
    rw [hinges_cons]
    exact (hinge h.1).add (ih h.2)

theorem exists_list (hf : IsSum f) : ∃ s, (∀ p : Pair, p ∈ s → p.b < 0) ∧ f = hinges s := by
  induction hf with
  | zero => exact ⟨[], by simp⟩
  | @hinge p hp => exact ⟨[p], by simp [hp]⟩
  | add _ _ ih jh =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨t, ht, rfl⟩ := jh
    exact ⟨s ++ t, fun p h => (List.mem_append.mp h).elim (hs p) (ht p), (hinges_append ..).symm⟩

theorem smul (hf : IsSum f) {c : ℝ} (hc : 0 ≤ c) : IsSum (c • f) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul]
    exact zero
  induction hf with
  | zero => rw [smul_zero]; exact zero
  | @hinge p hp =>
    convert hinge (p := c • p) (mul_neg_of_pos_of_neg hc hp) using 1
    ext P
    simp [posPart_def, mul_max_of_nonneg _ _ hc.le]
  | add _ _ ih jh => rw [smul_add]; exact ih.add jh

theorem nonneg (hf : IsSum f) : 0 ≤ f := by
  induction hf with
  | zero => exact le_rfl
  | hinge _ => exact posPart_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh

end IsSum

inductive Pays (t : ℝ) : PL → ℝ → Prop
| zero : Pays t 0 0
| hinge {p : Pair} : p.b < 0 → Pays t p.pl⁺ (wireQuote t p)
| add {f g : PL} {a b : ℝ} : Pays t f a → Pays t g b → Pays t (f + g) (a + b)

namespace Pays

variable {f : PL} {q : ℝ}

lemma toList (h : Pays t f q) :
    ∃ s : List Pair, (∀ p ∈ s, p.b < 0) ∧ f = hinges s ∧ q = quoteList t s := by
  induction h with
  | zero => exact ⟨[], by simp⟩
  | @hinge p hp => exact ⟨[p], by simp [hp]⟩
  | add _ _ ih jh =>
    obtain ⟨l,hl,rfl,rfl⟩ := ih
    obtain ⟨m,hm,rfl,rfl⟩ := jh
    exact ⟨l ++ m, fun p h => (List.mem_append.mp h).elim (hl p) (hm p), by simp⟩

lemma isSum (h : Pays t f q) : IsSum f := by
  obtain ⟨l,hl,rfl,_⟩ := h.toList
  exact IsSum.of_list hl

lemma smul (h : Pays t f q) {c : ℝ} (hc : 0 ≤ c) : Pays t (c • f) (c*q) := by
  rcases hc.eq_or_lt with rfl|hc
  · rw [zero_smul,zero_mul]
    exact zero
  induction h with
  | zero => rw [smul_zero,mul_zero]; exact zero
  | @hinge p hp =>
    rw [← wireQuote_scale _ _ hc]
    convert hinge (p := c • p) (mul_neg_of_pos_of_neg hc hp) using 1
    ext P
    simp [posPart_def, mul_max_of_nonneg _ _ hc.le]
  | add _ _ ih jh => rw [smul_add,mul_add]; exact ih.add jh

end Pays

/-! ### Four-hinge buffer -/

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Four hinges in coordinate directions at threshold `a`. -/
def buffer (a : ℝ) : PL := ∑ i, ((Pair.mk (e i) (-a)).pl⁺ + (Pair.mk (-e i) (-a)).pl⁺)

theorem buffer_apply (a : ℝ) (P : Plane) :
    buffer a P = ∑ i, ((⟪e i, P⟫ - a)⁺ + (⟪-e i, P⟫ - a)⁺) := by
  rw [buffer, PL.sum_apply]
  simp [posPart_def, sub_eq_add_neg]

variable {a : ℝ} {P : Plane}

theorem buffer_sum (ha : 0 < a) : IsSum (buffer a) := by
  rw [buffer, Fin.sum_univ_two]
  exact .add (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
    (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))

/-- Buffer pays at least half the norm past radius `4*a`. -/
theorem buffer_bound (h : 4 * a ≤ ‖P‖) : ‖P‖ ≤ 2 * buffer a P := by
  have : ‖P‖ ≤ buffer a P + 2 * a := by
    nth_rw 1 [← (e).sum_repr' P]
    refine (norm_sum_le ..).trans ?_
    rw [buffer_apply, show 2*a = ∑ _i : Fin 2, a by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, (e).norm_eq_one, mul_one, Real.norm_eq_abs, inner_neg_left]
    generalize ⟪e i, P⟫ = x
    exact abs_le'.mpr ⟨by linarith [le_posPart (x-a), posPart_nonneg (-x-a)],
      by linarith [le_posPart (-x-a), posPart_nonneg (x-a)]⟩
  linarith

theorem pays_buffer (t : ℝ) (ha : 0 < a) : Pays t (buffer a) (4 * potential t a) := by
  have h (u : Plane) (hu : ‖u‖ = 1) : Pays t (Pair.mk u (-a)).pl⁺ (potential t a) := by
    have heq : wireQuote t (Pair.mk u (-a)) = potential t a := by
      simp [wireQuote,hu,potential,neg_div,log_inv,one_div]
    rw [← heq]
    exact .hinge (neg_neg_of_pos ha)
  have f (i : Fin 2) := (h _ ((e).norm_eq_one i)).add
    (h (-(e i)) (by rw [norm_neg, (e).norm_eq_one]))
  rw [buffer, Fin.sum_univ_two]
  convert (f 0).add (f 1) using 1
  ring

end BoseMeasure
end OAI.NumberTheory.ExtendedRiemannHypothesis
