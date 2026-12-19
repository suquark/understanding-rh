import RH.Geometry.Reflection.Lanes.StickTyped
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

lemma peak {L : Type} [Fintype L] (X : Obj K Plane) (Y : L → Obj K Plane) (c : L → ℝ)
    (reach : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, ∃ j, J.score u X ≤ J.score u (Y j) + c j + δ) :
    ∀ᶠ u in G, ∃ j, J.score u X ≤ J.score u (Y j) + c j := by
  let t (j : L) := ((scoreLine X).sub (scoreLine (Y j))).sub (.fixed (c j))
  let row : Patch.Choice _ := Finset.univ.image (fun j => ({t j} : Finset (Patch.Line _)))
  have eq (u : Ω) (δ : ℝ) : Patch.Accept row (J.val u) δ ↔
      ∃ j, J.score u X ≤ J.score u (Y j) + c j + δ := by
    simp only [row,Patch.Accept,Finset.exists_mem_image,Patch.Fits,Finset.mem_singleton,forall_eq,
      Finset.mem_univ,true_and]
    apply exists_congr
    intro j
    change (scoreLine X).val (J.val u) - (scoreLine (Y j)).val (J.val u) - c j ≤ δ ↔ _
    rw [scoreLine_eq,scoreLine_eq]
    constructor <;> intro h <;> linarith only [h]
  have ok : Patch.Valid G J.val row := fun δ a => (reach δ a).mono fun u b => (eq ..).mpr b
  filter_upwards [J.closed row ok] with u h
  simpa only [add_zero] using (eq ..).mp h

lemma weighted {s : Finset Plane} {X L : Type} [Finite X] [Fintype L] [Nonempty L]
    (hs : s.Nonempty) (P : Layout Plane X) (sub : P.supp ⊆ s) (t : L → X → K)
    {w : ℝ} (pos : 0 ≤ w) (le : w ≤ Flat.width s) (len : L → ℝ) (nn : ∀ j, 0 ≤ len j)
    (kraft : ∑ j, (2:ℝ)^(-len j) ≤ 1) (B : Ω → ℝ)
    (each : ∀ j, ∀ᶠ u in G, J.score u (Raw.of P (t j)).obj + w * len j ≤ B u) :
    ∀ᶠ u in G, J.score u (Raw.of P (∑ j,t j)).obj ≤ B u + (Flat.width s-w)*bits L := by
  let T := (Raw.of P (∑ j,t j)).obj
  let Y (i) := (Raw.of P (t i)).obj
  let extra := (Flat.width s-w)*bits L
  let C (u : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i => J.score u (Y i) + w * len i)
  have cap (i) : ∀ᶠ u in G, J.score u (Raw.of P (t i)).obj + w * len i ≤ C u :=
    Eventually.of_forall fun u => Finset.le_sup' (fun i => J.score u (Y i) + w * len i) (Finset.mem_univ _)
  suffices h : ∀ᶠ u in G, ∃ i, J.score u T ≤ J.score u (Y i) + (w * len i + extra) by
    filter_upwards [h,eventually_all.mpr each] with u ⟨i,r⟩ e
    rw [← add_assoc] at r
    exact r.trans (add_le_add (e i) le_rfl)
  apply peak J T Y (fun i => w * len i + extra)
  intro δ hδ
  let k := ⌈3*Flat.width s/δ⌉₊+1
  have hk : 0 < k := Nat.succ_pos _
  have budget : 3*Flat.width s ≤ k * δ := (div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))
  filter_upwards [typed J hs P sub t pos le len nn kraft C cap _ (polyLength_pos 1 (Nat.card L) k)]
    with u hu
  have e := comparison_at (x:=C u + extra) (y:=J.score u T)
    (show 0 ≤ 3*Flat.width s from mul_nonneg (by norm_num) (pos.trans le))
    1 L hk (by simpa only [mul_one] using hu)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => J.score u (Y i) + w * len i) Finset.univ_nonempty
  have c : C u ≤ J.score u (Y i) + w * len i := Finset.sup'_le _ _ hi
  exact ⟨i,by linarith only [le_of_mul_le_mul_left (e.trans budget) (Nat.cast_pos.mpr hk),c]⟩

end LocalMirror.IceLane
end
