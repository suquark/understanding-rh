module
public import RH.Bounds.PrimePowers.High.Tents
public import RH.Bounds.PrimePowers.High.Install
public import RH.Bounds.PrimePowers.Sensors.ProductFormula
import all RH.Bounds.PrimePowers.Sensors.ProductFormula

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open NumberField Real OAI.NumberTheory.Transcendence.Tensor
variable {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
variable {V : View Plane L} 

namespace High
open Sensors
variable {n : ℕ} {z : Fin n → L → 𝓞 K}

/-- One window charges one signal at its left endpoint. -/
private noncomputable def added (r : Radius) (h : ℝ) (block : Block) : ℝ :=
  ∑ i : Fin block.length, (h+4) / (block.get i).left r

/-- Budget per signal, independent of the output count and prices. -/
public noncomputable def reserve (r : Radius) (h b : ℝ) : Hist → ℝ
  | [] => b
  | block :: hist => reserve r h b hist + added r h block

public lemma reserve_nonneg (r : Radius) {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hist : Hist) : 0 ≤ reserve r h b hist := by
  induction hist with
  | nil => exact hb
  | cons block hist ih =>
    exact add_nonneg ih (Finset.sum_nonneg fun i _ =>
      div_nonneg (by positivity) (Batch.left_pos ..).le)

/-- A common bound on inverse left endpoints controls the entire reserve.
The sum counts installed windows with multiplicity. -/
public lemma reserve_bound (r : Radius) {h b H : ℝ} {K : ℕ} (hH : h+4 ≤ H)
    (h0 : 0 ≤ H) (hist : Hist)
    (cap : ∀ t ∈ hist.flatten, 1 ≤ K * t.left r) :
    reserve r h b hist ≤ b + hist.flatten.length * (H*K) := by
  induction hist with
  | nil => simp [reserve]
  | cons block hist ih =>
    rw [List.flatten_cons] at cap ⊢
    have old := ih (fun t ht => cap t (List.mem_append_right _ ht))
    have fresh : added r h block ≤ block.length * (H*K) := by
      calc
        _ ≤ ∑ _ : Fin block.length, H*K := by
          apply Finset.sum_le_sum
          intro i _
          have hin : block.get i ∈ block := List.mem_iff_get.mpr ⟨_,rfl⟩
          rw [div_le_iff₀ (Batch.left_pos ..), mul_assoc]
          exact hH.trans (le_mul_of_one_le_right h0 (cap _ (List.mem_append_left _ hin)))
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [reserve,List.length_append,Nat.cast_add]
    exact (add_le_add old fresh).trans_eq (by ring)

end High
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
