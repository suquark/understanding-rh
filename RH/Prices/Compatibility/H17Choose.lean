module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Compatibility.H17Bundle

/-! The same translate must work for every wire and for the integer
target. A large coefficient on the wires makes a bad wire unaffordable.
A longer line makes the sum of the archimedean costs affordable. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Words
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter
open Setting Real
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {E : Type} [Fintype E] (l : E → Plane × Plane)
    (a : Lot K) {n : ℕ} (w : E → Fin n) (e : E)
    (d : Desk K) (Z : Kit K) {B : Finset Plane} {δ : ℝ}

lemma upper (sub : ∀ i ∈ B, i + shift l w ∈ d.S)
    (old : ∀ j, (l j).1 ∈ B ∧ (l j).2 ∈ B) (J : Finset E) (k : ℕ) :
    Under (d.requests Z) (fun u => k * ∑ j ∈ J, localGap l w j u) (fun _ => 0) := by
  have each (j : E) (_ : j ∈ J) := (backwards l w j d Z).trans
    (Lot.gap_limit d Z (sub _ (old j).1) (sub _ (old j).2))
  have h := (Under.sum J _ _ each).mul (Nat.cast_nonneg k)
  simpa only [Finset.sum_const_zero,mul_zero] using h

lemma separate (sub : ∀ i ∈ B, i + shift l w ∈ d.S) (sites : a.L.supp ⊆ B)
    (old : ∀ j, (l j).1 ∈ B ∧ (l j).2 ∈ B) (k : ℕ) (hd : 0 < δ)
    (hk : log a.mass + δ ≤ k*δ) :
    ∀ᶠ u in d.requests Z, -δ/2 ≤ combined l a w k u →
      -a.view (shift l w) u ≤ δ ∧ ∀ j, -localGap l w j u ≤ δ := by
  have test := (a.from_view (shift l w) d Z).trans
    ((a.moved _).pay_limit d Z (a.moved_cover _ fun i hi => sub i (sites hi)))
  have rest (j : E) : Under (d.requests Z) (combined l a w k)
      (fun u => log a.mass+k*localGap l w j u) := by
    apply (test.add (upper l w d Z sub old (Finset.univ.erase j) k)).amend
    intro u
    unfold combined
    rw [← Finset.add_sum_erase Finset.univ (fun i => localGap l w i u) (Finset.mem_univ j)]
    rw [show (a.moved (shift l w)).mass = a.mass from rfl]
    exact le_of_eq (by ring)
  have kp : 0 < (k:ℝ) := pos_of_mul_pos_left
    ((add_pos_of_nonneg_of_pos (log_nonneg (by exact_mod_cast a.positive)) hd).trans_le hk) hd.le
  filter_upwards [upper l w d Z sub old Finset.univ k _ (half_pos hd),
    eventually_all.mpr (fun j => rest j _ (half_pos hd))] with u cap wires
  intro good
  constructor
  · unfold combined at good
    linarith only [cap,good]
  intro j
  apply le_of_mul_le_mul_left _ kp
  linarith only [wires j,good,hk]

lemma choose {W : Type} [Fintype W] [Nonempty W] (f : W → ℝ)
    (n k m : ℕ) (hn : 0 < n) (hd : 0 < δ) (cost : k*(m:ℝ) ≤ n*(δ/8))
    (good : -(δ/4) ≤ n * (∑ w, f w) + k * (m:ℝ) * (Fintype.card W:ℝ) * (log 2)) :
    ∃ w, -δ/2 ≤ f w := by
  obtain ⟨w,_,top⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have bound := Finset.sum_le_sum top
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  have c : log 2 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have lo : 1 ≤ (n:ℝ)*Fintype.card W :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (by exact_mod_cast Fintype.card_pos)
  have wire := mul_le_mul_of_nonneg_left c
    (show 0 ≤ k*(m:ℝ)*(Fintype.card W:ℝ) by positivity)
  have room := mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (Fintype.card W) : (0:ℝ) ≤ _)
  refine ⟨w,le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le lo)⟩
  linarith only [good,wire,room,mul_le_mul_of_nonneg_right lo hd.le,
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg n)]

lemma victory (k : ℕ) (hn : 0 < n) (hd : 0 < δ)
    (hk : log a.mass + δ ≤ k*δ)
    (cost : k*(Fintype.card E:ℝ) ≤ n*(δ/8))
    (sub : ∀ w : E → Fin n, ∀ i ∈ B, i + shift l w ∈ d.S)
    (sites : a.L.supp ⊆ B) (old : ∀ j, (l j).1 ∈ B ∧ (l j).2 ∈ B)
    (bound : Under (d.requests Z) (fun _ => 0)
      (fun u => n * (∑ w : E → Fin n, combined l a w k u) +
        k * (Fintype.card E:ℝ) * (Fintype.card (E → Fin n):ℝ) * (log 2))) :
    ∀ᶠ u in d.requests Z, ∃ w : E → Fin n,
      -a.view (shift l w) u ≤ δ ∧ ∀ j, -localGap l w j u ≤ δ := by
  have : Nonempty (E → Fin n) := ⟨fun _ => ⟨0,hn⟩⟩
  filter_upwards [bound (δ/4) (by positivity),
    eventually_all.mpr (fun w => separate l a w d Z (sub w) sites old k hd hk)] with u h cap
  obtain ⟨w,win⟩ := choose (fun w : E → Fin n => combined l a w k u)
    n k (Fintype.card E) hn hd cost (by linarith only [h])
  exact ⟨w,cap w win⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Words
end
