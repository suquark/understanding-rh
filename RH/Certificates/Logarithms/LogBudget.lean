-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Logarithms.LogLaws

/-! For an integer target the mass is the sum of the absolute entries.
The total local discount is at most the logarithm of this sum. A wire
uses mass one and hence has zero budget. -/
@[expose] public section
namespace ExactPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting
variable {X A : Type*} {I : Type}

def total (f : I → Lin X) : List I → Lin X
  | [] => .zero
  | i::l => (f i).plus (total f l)

theorem total_ok (f : I → Lin X) (l : List I) (x : X → ℝ) :
    (total f l).eval x = (l.map fun i => (f i).eval x).sum := by
  induction l <;> simp_all [total,Lin.eval]

def budget (rate : ℚ) (H : A → X) (P : I → A → X) (places : List I) (a : A) (m : ℕ) : Test X :=
  .le .zero ((total (fun i => (Lin.var (P i a)).minus (globalAt rate (H a))) places).plus
    (Lin.log m))

theorem budget_ok [Fintype I] (rate : ℚ) (H : A → X) (P : I → A → X) (a : A) (m : ℕ)
    (x : X → ℝ) (δ : ℝ) :
    (budget rate H P Finset.univ.toList a m).holds δ x ↔
    -δ ≤ recorded (fun a => x (H a) / (rate:ℝ)) (fun i => x ∘ P i) a m := by
  simp only [budget,Test.le_ok,Lin.eval_zero,globalAt_eval,Lin.eval,total_ok,Lin.eval_minus,
    Finset.sum_map_toList,Lin.eval_log,
    recorded,Function.comp_apply,zero_sub]
  exact neg_le

namespace Test

def vars : Test X → List X
  | .no | .yes => []
  | .atom a => a.vars
  | .both s t | .either s t => s.vars ++ t.vars

theorem congr (t : Test X) (δ : ℝ) {x y : X → ℝ} (e : ∀ i ∈ t.vars, x i = y i) :
    t.holds δ x ↔ t.holds δ y := by
  induction t with
  | no | yes => rfl
  | atom f => simp only [holds, f.congr e]
  | both s t ih jh | either s t ih jh =>
    simp only [holds,ih (fun i hi => e i (by simp [vars,hi])),
      jh (fun i hi => e i (by simp [vars,hi]))]

def protect (t : Test X) (p : X → Bool) : Test X :=
  t.both (all (fun i => .le .zero (.var i)) (t.vars.filter p))

noncomputable def clip (p : X → Bool) (x : X → ℝ) (i : X) : ℝ := if p i then max 0 (x i) else x i

theorem allow {t : Test X} {δ : ℝ} {x : X → ℝ} (p : X → Bool)
    (h : t.holds δ x) (pos : 0 ≤ δ) (e : ∀ i, p i → 0 ≤ x i) :
    (t.protect p).holds δ x := by
  refine ⟨h,(all_ok ..).mpr ?_⟩
  intro i hi
  rw [le_ok,Lin.eval_zero,Lin.eval]
  exact (sub_nonpos.mpr (e i (List.mem_filter.mp hi).2)).trans pos

theorem accept {t : Test X} {x : X → ℝ} (p : X → Bool)
    (h : (t.protect p).holds 0 x) : t.holds 0 (clip p x) := by
  refine (t.congr 0 ?_).mp h.1
  intro i hi
  by_cases e : p i = true
  · have a := (all_ok ..).mp h.2 i (List.mem_filter.mpr ⟨hi,e⟩)
    rw [le_ok,Lin.eval_zero,Lin.eval,sub_nonpos] at a
    simp [clip,e,max_eq_right a]
  · simp [clip,e]

end Test
end ExactPrice
