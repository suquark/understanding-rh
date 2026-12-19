module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Low.RationalMesh
public import Mathlib.Data.Finset.Sort

public import RH.Bounds.PrimePowers.Low.Near
public import RH.Bounds.PrimePowers.Low.Tune
public import RH.Primes.Bands.Band

/-!
# Low sensors: the profiles

Place straight tents along a logarithmic net in the frequency band. Some
tent reaches the required depth at each point near the band. Conversely a
tent is positive only in a slight enlargement of its corresponding interval.

For rational inputs, use rational centers with log radius 7η²/4 and a relative slope increase of `3η`.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open Primes Real Set

variable (r : Resolution)

def radius : ℝ := 7 / 4 * r.η ^ 2

variable {B : Band} {x : ℝ}

/-- Within a fixed low, changing the interval while keeping its center
leaves the whole tent and its signal unchanged. -/
def nodes (B : Band) : Finset ℝ := Mesh.centers r.η B.intervals

@[expose] def Index (B : Band) : Type := Fin (r.nodes B).card

@[no_expose]
instance (B : Band) : Fintype (r.Index B) := by unfold Index; infer_instance

lemma index_card_le (B : Band) :
    Fintype.card (r.Index B) ≤ B.logLength / (3 * r.η ^ 2) + B.card := by
  change (Fintype.card (Fin (r.nodes B).card) : ℝ) ≤ _
  rw [Fintype.card_fin]
  calc
    _ ≤ ∑ I ∈ B.intervals, ((Mesh.points r.η I.1 I.2).card : ℝ) := by
      rw [← Nat.cast_sum, nodes, Mesh.centers]
      exact Nat.cast_le.mpr Finset.card_biUnion_le
    _ ≤ ∑ I ∈ B.intervals, ((log I.2 - log I.1) / (3*r.η^2) + 1) :=
      Finset.sum_le_sum fun I h => (Mesh.points_spec r.pos r.small (B.pos I h) (B.lt I h)).1
    _ = _ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      simp [Band.logLength, Band.card]

def center (j : r.Index B) : ℝ := (r.nodes B).orderEmbOfFin rfl j

theorem nodes_printed {D : Finset (ℚ × ℚ)} {h : ℚ}
    (eq : B.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    (e : (h:ℝ) = r.η) :
    r.nodes B = (Mesh.centers h D).image (fun q : ℚ => (q:ℝ)) := by
  rw [nodes,eq,← e,Mesh.centers_cast]

theorem node_count {D : Finset (ℚ × ℚ)} {h : ℚ}
    (eq : B.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ))))
    (e : (h:ℝ) = r.η) :
    (Mesh.centers h D).card = (r.nodes B).card := by
  rw [r.nodes_printed eq e,Finset.card_image_of_injective _ Rat.cast_injective]

private lemma center_pos (j : r.Index B) : 0 < r.center j := by
  have mem : r.center j ∈ r.nodes B := Finset.orderEmbOfFin_mem ..
  obtain ⟨I,hI,h⟩ := Finset.mem_biUnion.mp mem
  exact ((Mesh.points_spec r.pos r.small (B.pos I hI) (B.lt I hI)).2.1 _ h).1

private lemma center_mem (j : r.Index B) : r.center j ∈ B.carrier := by
  have mem : r.center j ∈ r.nodes B := Finset.orderEmbOfFin_mem ..
  obtain ⟨I,hI,hm⟩ := Finset.mem_biUnion.mp mem
  have h := ((Mesh.points_spec r.pos r.small (B.pos I hI) (B.lt I hI)).2.1 _ hm).2
  have lo := B.pos _ hI
  have hi := lo.trans (B.lt _ hI)
  exact B.interval_subset hI ⟨((log_lt_log_iff lo (r.center_pos j)).mp h.1).le,
    ((log_lt_log_iff (r.center_pos j) hi).mp h.2).le⟩

private lemma covered (hx : x ∈ B.carrier) :
    ∃ j : r.Index B, |log x - log (r.center j)| ≤ r.radius := by
  obtain ⟨I,hI,hlo,hhi⟩ := B.mem_carrier.mp hx
  obtain ⟨q,hq,h⟩ := (Mesh.points_spec r.pos r.small (B.pos I hI) (B.lt I hI)).2.2 (log x)
    ⟨log_le_log (B.pos I hI) hlo,log_le_log (B.pos_of_mem hx) hhi⟩
  have mem : q ∈ r.nodes B := Finset.mem_biUnion.mpr ⟨I,hI,hq⟩
  obtain ⟨j,hj⟩ := ((r.nodes B).orderIsoOfFin rfl).surjective ⟨q,mem⟩
  have ce : r.center (B:=B) j = q := congrArg Subtype.val hj
  exact ⟨j,by rw [ce]; exact h⟩

/-! ### Low sensor tents -/

variable {v s : ℝ}

lemma factor_le : 1 + 3 * r.η ≤ 5 / 4 := by linarith [r.small]

private lemma slope_lt (hv : 0 < v) : (1 + 3 * r.η) * v < v / r.η := by
  rw [lt_div_iff₀ r.pos, mul_right_comm]
  apply mul_lt_of_lt_one_left hv
  nlinarith [r.pos, r.small]

/-- Tent centered at the grid point indexed by `j`. -/
def tent (hv : 0 < v) (j : r.Index B) : Tent :=
  Tent.near (mul_pos (by have := r.pos; positivity) hv) (r.slope_lt hv) (r.center_pos j)

variable (hv : 0 < v)

lemma validCut {f : ℝ} (hf : 0 < f) (hf' : ∀ y ∈ B.carrier, f ≤ y) (j : r.Index B) :
    (r.tent hv j).ValidCut (f / 2) :=
  Tent.near_validCut _ _ _ (half_pos hf) (by gcongr; exact hf' _ (r.center_mem j))

lemma ceiling (j : r.Index B) (s : ℝ) :
    (r.tent hv j).W s ≤ (1 + 3 * r.η) * v * s := by
  rw [tent, Tent.W_near]
  exact sub_le_self _ (mul_nonneg (div_pos hv r.pos).le (abs_nonneg _))

private lemma displacement {S : ℝ} (hs : 0 < s) (hS : 0 < S)
    (h : |log s - log S| ≤ r.η ^ 2 + r.radius) :
    |s - S| ≤ 23 / 8 * r.η ^ 2 * s := by
  have h₁ := add_one_le_exp (log s - log S)
  have h₂ := add_one_le_exp (log S - log s)
  rw [exp_sub,exp_log hs,exp_log hS,le_div_iff₀ hS] at h₁
  rw [exp_sub,exp_log hS,exp_log hs,le_div_iff₀ hs] at h₂
  have h' : |log s - log S| ≤ 11 / 4 * r.η ^ 2 := by
    unfold radius at h
    linarith only [h]
  obtain ⟨ha,hb⟩ := abs_le.mp h'
  have lo := mul_le_mul_of_nonneg_right ha hS.le
  have hi := mul_le_mul_of_nonneg_right hb hs.le
  have hsmall : r.η ^ 2 ≤ 1 / 100 := by nlinarith [r.pos,r.small]
  have hm : S ≤ 23 / 22 * s := by
    linarith only [h₁,hS,lo,mul_le_mul_of_nonneg_right hsmall hS.le]
  exact abs_le.mpr ⟨by linarith only [lo,h₁,mul_le_mul_of_nonneg_left hm (sq_nonneg r.η)],
    by linarith only [hi,h₂,mul_nonneg (sq_nonneg r.η) hs.le]⟩

/-- All points within η² of the interval in log coordinates are covered. -/
lemma depth (hx : x ∈ B.carrier) (hs : 0 < s) (h : |log s - log x| ≤ r.η ^ 2) :
    ∃ j : r.Index B, (1 + r.η / 8) * (v * s) ≤ (r.tent hv j).W s := by
  obtain ⟨j,hj⟩ := r.covered hx
  have h₀ := r.displacement hs (r.center_pos j) ((abs_sub_le _ _ _).trans (add_le_add h hj))
  refine ⟨j, ?_⟩
  rw [tent,Tent.W_near,le_sub_comm]
  refine (mul_le_mul_of_nonneg_left h₀ (div_pos hv r.pos).le).trans_eq ?_
  field_simp [r.pos.ne']
  ring

lemma touch (hx : x ∈ B.carrier) (hs : 0 < s) (h : |log s - log x| ≤ r.η ^ 2) :
    ∃ j : r.Index B, v * s ≤ (r.tent hv j).W s := by
  obtain ⟨j,hj⟩ := r.depth hv hx hs h
  exact ⟨j,(le_mul_of_one_le_left (mul_pos hv hs).le (by linarith [r.pos])).trans hj⟩

lemma support (j : r.Index B) (h : 0 ≤ (r.tent hv j).W s) :
    0 < s ∧ ∃ x ∈ B.carrier, |log s - log x| ≤ 3 * r.η := by
  rw [tent] at h
  have hsteep : 2 * ((1 + 3 * r.η) * v) < v / r.η * (3 * r.η) := by
    rw [show v / r.η * (3 * r.η) = 3 * v by field_simp [r.pos.ne'], ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith [r.small]) hv
  obtain ⟨hs, hd⟩ := Tent.near_support _ _ _ (by linarith [r.small]) hsteep h
  exact ⟨hs, _, r.center_mem j, hd.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
