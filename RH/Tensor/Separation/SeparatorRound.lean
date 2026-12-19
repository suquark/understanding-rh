module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Separation.SeparatorDecision
public import RH.Tensor.Separation.SeparatorBlock

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

/-- Next key, volume, degree and the candidate list. -/
abbrev Header (M : ℕ) := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)

def volOf (a : Header M) : ℕ := a.2.1.val
def degOf (a : Header M) : ℕ := a.2.2.1.val
def targetsOf (a : Header M) := a.2.2.2
def loadOf (Q : ℕ) (a : Header M) := Q * degOf a + volOf a

/-- One counter flags edges to eligible neighbors skipped by the list.
Each remaining slot counts the multiplicity at that name. -/
abbrev Sample := Option Trial
abbrev DartStat := Option Sample
abbrev Stat := Option DartStat

abbrev mass (k : Trial) : DartStat := some (some k)

def selected (i : Fin M) (a : Header M) (j : Fin M) : Sample → Prop
  | none => ¬ Covers i (targetsOf a) j
  | some k => j = targetsOf a k

def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some s => selected i a j s ∧ Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j

open Classical in
def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def listed (i : Fin M) (q : Trial → Fin M) (z : Stat → ℕ) : Prop :=
  (∀ k, q k = i ∨ 0 < z (some (mass k)) ∧ Fresh q k (q k)) ∧ z (some (some none)) = 0

def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  listed i (targetsOf a) z ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 32 * Q * z (some (mass k))) a.1

def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

abbrev total := Block.tot (system M Q) G p (h ∘ p)

theorem totalVol (i) : total G p Q h i none = vol p i := rfl

open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl

theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]

theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = names (tally G p Q (fun j => (h j).1) i) i) ∧
    Rule G p Q (fun i => (h i).1) := by
  classical
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  let w := tally G p Q (fun j => (h j).1)
  have at_sample (i) (s : Sample) : total G p Q h i (some (some s)) =
      ∑ j, if selected i (h i) j s then w i j else 0 := by
    rw [census]
    simp only [counts, hl, w, tally, ite_and]
  have at_mass (i k) : total G p Q h i (some (mass k)) = w i (targetsOf (h i) k) := by
    rw [mass, at_sample, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun _ _ hj => ite_eq_right hj
  have ok (i) : listed i (targetsOf (h i)) (total G p Q h i) ↔
      targetsOf (h i) = names (w i) i := by
    have zero : w i i = 0 := ite_eq_right (by simp [Before])
    rw [listed, ← names_check zero]
    simp only [at_mass]
    apply and_congr_right
    intro _
    rw [at_sample, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp only [mem_univ, forall_true_left, selected]
    exact forall_congr' fun j => by
      by_cases h : Covers i (targetsOf (h i)) j <;> simp [h]
  simp only [at_mass, hl, ok]
  refine and_congr_right fun ht => ?_
  simp only [ht]; rfl

/-! ## Local certificate -/

abbrev Label (M : ℕ) := Block.Label M 4 (Header M) Stat

def merge (r : Label M) : Fin M := r.1.1

def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (system M Q)

variable {G p}

def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)

variable {n : V → Fin M}

/-- Generate the update and its unique vertex labels in one pass. -/
theorem record (hn : Injective n) (hp : Led G n p) :
    ∃ c f, Valid G n p Q c ∧ (∀ d, Valid G n p Q d → d = c) ∧
      Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    names (tally G p Q f i) i)
  have ok : Block.Solution (system M Q) G p a :=
    (solution_iff ..).mpr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩
  have only (d) (hd : Block.Solution (system M Q) G p d) : d = a := by
    obtain ⟨v, degree', t, r⟩ := (solution_iff ..).mp hd
    exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
      (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (degree' i)) ((t i).trans (by rw [uniq _ r]))))
  obtain ⟨c,hc,u,eq⟩ := Block.compile hn hp ok only
  exact ⟨c, f, hc, u, hf.step, fun v => congrArg Prod.fst (eq v)⟩

theorem stat_card : Nat.card Stat = 35 := by
  simp [Nat.card_eq_fintype_card, Stat, DartStat, Sample, Trial]

def expn := 36 + (3 + 2 * 35)

theorem card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, expn, pow_add]
  apply Nat.mul_le_mul
  · simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
    rw [show 36 = 1 + (1 + (2 + 32)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 32 = z
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
        (Nat.pow_le_pow_left (by omega : M ≤ M+2) z)))
  · rw [Nat.card_prod, Nat.card_fun, stat_card, Nat.card_fin, pow_add, pow_mul]
    apply Nat.mul_le_mul
    · rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, show 3=1+2 from rfl, pow_add, pow_one]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega : 2 ≤ M+2) 2)
    · apply Nat.pow_le_pow_left
      rw [pow_two, mul_add, add_mul]; omega

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
