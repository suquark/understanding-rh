module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Integration.Wide
public import RH.Digits.Comparison.LowSignal
import RH.Geometry.Integration.Width

/-!
# Low sensor accounts

Envelope allowances for two comparisons, per low signal:

* Cost of installing its sensors (`install`).
* Loss from lowering all its sensors at once (`lower`), used to bound
  archimedean expenses. This uses the angular budget.

We also bound the entropy error per low signal.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-! ### Excess over cell support -/

open ArcCost (excess)

private def mass (C : Cell) (u : ℝ) : ℝ := ArcCost.amount (excess C u)

section
variable (C : Cell) (u : ℝ)

private lemma mass_nonneg : 0 ≤ mass C u := ArcCost.cell_nonneg C u

private lemma mass_zero : mass C 0 = 0 := by
  have h : excess C 0 = fun _ => 0 := by
    ext P
    rw [excess, zero_mul]
    exact max_eq_right (sub_nonpos.mpr (C.support_nonneg_apply P))
  rw [mass,h,ArcCost.Has.zero.value]

private lemma mass_add {c : ℝ} (hc : 0 ≤ c) :
    mass C (u + c) ≤ mass C u + c := by
  have p := (ArcCost.cell_mass C u).add (ArcCost.horizontal.scale c)
  rw [mul_one] at p
  apply (ArcCost.cell_mass C (u+c)).compare p
  intro P
  simp only [excess,add_mul,add_sub_right_comm]
  exact max_le (add_le_add (le_max_left ..)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hc))
    (add_nonneg (le_max_right ..) (mul_nonneg hc (le_max_right _ _)))

private lemma mass_le (hu : 0 ≤ u) : mass C u ≤ u := by
  simpa only [zero_add, mass_zero] using mass_add C 0 hu
end

/-! ### Restricting to widened bands -/

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {E : Type} (r : Resolution) (a : Low Q E)
variable {B b : ℝ}

private lemma length_add_nonneg (hB : 0 ≤ B) :
    0 ≤ log Q.q + B * (6 * r.η) := by
  refine add_nonneg (log_nonneg ?_) ?_
  · exact_mod_cast Q.prime_q.one_lt.le
  · have := r.pos; positivity

private lemma allowance {u : ℝ} (hu : 0 ≤ u) (hcard : a.S.card ≤ B) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ ArcCost.Allowance g ((log Q.q + B * (6 * r.η)) * mass a.cell u) ∧
      ∀ (j : r.Index a.S) (P : Plane), 0 ≤ (r.tent a.v_pos j).W (P 0) →
        u * P 0 - a.cell.support P ≤ g P := by
  obtain ⟨g,hg,hi,h⟩ := ArcCost.widen r a.S a.v_pos hu (C:=a.cell) (ArcCost.cell_mass a.cell u)
  refine ⟨g,hg,hi.mono ?_,fun j P hp => (le_max_left _ _).trans (h j P hp)⟩
  rw [a.fundamental.length]
  refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg a.cell u)
  have := r.pos
  gcongr

/-! ### Installation cost -/

/-- Allowance above support for installing all low sensors on this signal. -/
lemma install_band (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) (hv : a.v ≤ B) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ ArcCost.Allowance g (a.charge + 3 / 4 * (1 / B)) ∧
      ∀ (j : r.Index a.S) (P : Plane),
        (r.tent a.v_pos j).W (P 0) ≤ a.cell.support P + g P := by
  have hη := r.pos
  have hp := a.v_pos
  have hB := ht.bound_pos
  have hu : 0 ≤ (1 + 3 * r.η) * a.v := by positivity
  obtain ⟨g, hg, hi, h⟩ := r.allowance a hu hcard
  refine ⟨g, hg, hi.mono ?_, ?_⟩
  · -- Replacing the widened bands and slopes costs ≤ 1/B
    have hm : mass a.cell ((1 + 3 * r.η) * a.v) ≤ mass a.cell a.v + 3 * r.η * B := by
      rw [add_mul, one_mul]
      refine (mass_add a.cell a.v (by positivity)).trans ?_
      gcongr
    let D := B * (6 * r.η)
    let D' := B * (8 * r.η)
    have hL : 0 ≤ log Q.q := log_nonneg (by exact_mod_cast Q.prime_q.one_lt.le)
    have hD : D ≤ D' := by unfold D D'; gcongr; norm_num
    have hs : mass a.cell a.v ≤ B := (mass_le _ _ hp.le).trans hv
    calc
      _ ≤ (log Q.q + D) * (mass a.cell a.v + 3 * r.η * B) :=
        mul_le_mul_of_nonneg_left hm (r.length_add_nonneg hB.le)
      _ = a.charge + ((log Q.q + D) * (3 * r.η * B) + D * mass a.cell a.v) := by
        change _ = log Q.q * mass a.cell a.v + _
        ring
      _ ≤ a.charge + ((log Q.q + D') * (3 * r.η * B) + D * B) := by
        have hp' : 0 ≤ D := by unfold D; positivity
        gcongr
      _ = a.charge + 3 / 4 * ((log Q.q + D') * (4 * r.η * B) + D' * B) := by
        unfold D D'
        ring
      _ ≤ _ := by gcongr; exact ht.cost_error

  · intro j P
    rcases le_total ((r.tent a.v_pos j).W (P 0)) 0 with hz | hz
    · exact hz.trans (add_nonneg (a.cell.support_nonneg_apply P) (hg P))
    · exact (r.ceiling _ j _).trans (sub_le_iff_le_add'.mp (h j P hz))

/-! ### Paying for a joint intercept shift -/

lemma low_validCut (j : r.Index a.S) :
    (r.tent a.v_pos j).ValidCut (a.s / 2) :=
  r.validCut _ a.s_pos (fun _ => a.s_le) j

/-- The support bound already forces s ≥ 2/3 of the band floor.
Thus the excess at doubled slope pays with coefficient 2. -/
private lemma twice {j : r.Index a.S} {P : Plane}
    (h : a.cell.support P < (r.tent a.v_pos j).W (P 0)) :
    a.s * a.v ≤ 2 * (2 * a.v * P 0 - a.cell.support P) := by
  obtain ⟨hp,x,hx,hd⟩ := r.support a.v_pos j ((a.cell.support_nonneg_apply P).trans h.le)
  have hclose := abs_sub_le_of_log_close hp (a.S.pos_of_mem hx) (by linarith [r.small]) hd
  have hsize : a.s ≤ 3 / 2 * P 0 := by
    linarith only [(abs_le.mp hclose).1, a.s_le hx, hp,
      mul_le_mul_of_nonneg_right r.small hp.le]
  have hsup : a.cell.support P ≤ 5 / 4 * a.v * P 0 := by
    refine h.le.trans ((r.ceiling _ j _).trans ?_)
    have := a.v_pos
    gcongr
    exact r.factor_le
  linarith only [hsup,mul_le_mul_of_nonneg_right hsize a.v_pos.le]

/-- Lost-depth allowance over support and lowered sensors. -/
lemma lower_band (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) {α : ℝ} (hα : 0 ≤ α) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ ArcCost.Allowance g (α * (b ^ 2 / 2) * a.budget) ∧
      ∀ (j : r.Index a.S) (P : Plane),
        (r.tent a.v_pos j).W (P 0) ≤ max (a.cell.support P)
          (((r.tent a.v_pos j).lower (α * (a.h + 3 * b))).W (P 0)) + g P := by
  have hv := a.v_pos
  have hs := a.s_pos
  have hh := a.h_nonneg
  have hb : 0 ≤ b := by linarith only [ht.large]
  let δ := α * (a.h + 3 * b)
  let w := δ * 2 / (a.s * a.v)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  obtain ⟨f, hf, hi, h⟩ := r.allowance a (show 0 ≤ 2 * a.v by positivity) hcard
  have hn (P) := mul_nonneg hw (hf P)
  refine ⟨fun P => w * f P, hn, (hi.scale hw).mono ?_, ?_⟩
  · -- Factoring to match the budget
    let M := mass a.cell (2 * a.v)
    let L := log Q.q + B * (6 * r.η)
    have hM : 0 ≤ M := mass_nonneg ..
    have hL : 0 ≤ L := r.length_add_nonneg ht.bound_pos.le
    have hh' : a.h + 3 * b ≤ 3 * b * (1 + a.h) := by nlinarith only [ht.large, hh]
    calc
      _ ≤ (α * (3 * b * (1 + a.h)) * 2 / (a.s * a.v)) * (L * M) := by
        change (_ * _ * 2 / _) * (L * M) ≤ _
        gcongr
      _ = α * (b * (L * 12) / 2) * a.budget := by
        change _ = _ * ((1 + a.h) / a.s * (M / a.v))
        ring
      _ ≤ _ := by
        rw [sq]
        have := a.budget_nonneg
        gcongr
        unfold L
        have hB := ht.bound_pos
        have hη := r.pos
        refine le_trans ?_ ht.length
        gcongr
        norm_num
  · intro j P
    rcases lt_or_ge (a.cell.support P) ((r.tent a.v_pos j).W (P 0)) with hsup | hsup
    · have hd : a.s * a.v ≤ 2 * f P :=
        (r.twice a hsup).trans (mul_le_mul_of_nonneg_left
          (h j P ((a.cell.support_nonneg_apply P).trans hsup.le)) (by norm_num))
      refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
      rw [Tent.W_lower, max_eq_left hδ]
      rw [← sub_le_iff_le_add', sub_sub_cancel]
      change δ ≤ δ * 2 / (a.s * a.v) * f P
      rw [div_mul_eq_mul_div, mul_assoc]
      exact (le_div_iff₀ (mul_pos hs hv)).mpr (mul_le_mul_of_nonneg_left hd hδ)
    · exact le_add_of_le_of_nonneg (hsup.trans (le_max_left _ _)) (hn P)

/-! ### Entropy error -/

lemma mesh_entropy (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) (hs : a.s⁻¹ ≤ B) :
    4 * (∑ _ : r.Index a.S, exp (-(3 * b)) / (a.s / 2)) ≤ 1 / B := by
  have hc : Fintype.card (r.Index a.S) ≤ log Q.q / (3 * r.η ^ 2) + B := by
    rw [← a.fundamental.length]
    exact (r.index_card_le a.S).trans (add_le_add_right hcard _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_eq_mul_inv, inv_div, div_eq_mul_inv, ← mul_assoc]
  have hcc : (Fintype.card (r.Index a.S):ℝ) ≤ log Q.q / r.η^2 + B := by
    refine hc.trans ?_
    have hq : 0 ≤ log Q.q := log_nonneg (by exact_mod_cast Q.prime_q.one_lt.le)
    gcongr <;> nlinarith [r.pos]
  refine le_trans ?_ ht.entropy
  have := a.s_pos
  have : 0 ≤ log Q.q / r.η ^ 2 + B := (Nat.cast_nonneg _).trans hcc
  gcongr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
