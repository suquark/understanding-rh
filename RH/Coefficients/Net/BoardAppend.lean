module
public import RH.Coefficients.Net.NetBoard
/-! Appending a marked mask leaves all seed rows in their original
block. Keep the polynomial substitution fixed in both table orders. -/
@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Tensor
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board
open Paper Score
variable {Ω : Type*} {G : Filter Ω} {R K L I X Y : Type} [CommRing R] [Field K]
    {p : ℕ} {T : Bose R L I} {S : Finset (Seed T p)} {C : Tables G R K L p}
    (B : Board C S X)
    (M : Mask) (a : ℝ) (z : Signal R L X) (hz : payable C.D C.P C.t B.W.ρ a z)

def append : Board C S (X ⊕ M.Y) where
  W := B.W.append M a z hz C.hs.ultra
  j := Sum.inl ∘ B.j
  U := Sum.inl ∘ B.U
  old d := (B.old d).trans ((B.W.append_into M a z hz C.hs.ultra).go d)
  free := B.free
  pin := B.pin

theorem append_z : (B.append M a z hz).z = fun i => Signal.rename Sum.inl (B.z i) := by
  funext i
  simp only [Board.z, append, Function.comp_apply, map_sub, Signal.rename_C, Signal.rename_var]

theorem append_high :
    (B.high.mask M (Signal.rename Sum.inl z)).Embeds (B.append M a z hz).high
      (swapRight X S M.Y) := by
  unfold high table
  rw [B.append_z M a z hz]
  unfold append
  rw [Weighted.append_one]
  exact Box.mask_embeds _ _ _ _ _ _

theorem append_low :
    (B.low.mask (M.shift (-a)) (Signal.rename Sum.inl z)).Embeds (B.append M a z hz).low
      (swapRight X S M.Y) := by
  unfold low table
  rw [B.append_z M a z hz]
  unfold append
  rw [Weighted.append_zero]
  exact Box.mask_embeds _ _ _ _ _ _

variable [Finite X]

theorem append_cold :
    C.cold.run (B.append M a z hz).low =
    C.cold.run (B.low.mask (M.shift (-a)) (Signal.rename Sum.inl z)) := by
  unfold low table
  rw [B.append_z M a z hz]
  unfold append
  rw [Weighted.append_zero]
  exact (Box.run_mask _ _ _ _ _ _ _).1.symm

theorem append_hot {ι : Type} [Finite ι] (N : ι → Mask) (x : ι → Signal R L I) :
    C.hot.run ((B.append M a z hz).high.masks N
      (fun i => Signal.rename (B.append M a z hz).inc (x i))) =
    C.hot.run ((B.high.mask M (Signal.rename Sum.inl z)).masks N
      (fun i => Signal.rename Sum.inl (Signal.rename B.inc (x i)))) := by
  unfold high table
  rw [B.append_z M a z hz]
  unfold append inc
  rw [Weighted.append_one]
  symm
  refine (Box.run_mask C.hot (B.W.atScale 1)
    (fun i : S => Score.shift (-0) (i.val.A.rescale p))
    (fun i : S => Score.shift (-0) (i.val.B.rescale p)) B.z M z).2 N _ _ ?_
  intro i
  simp only [Signal.rename_rename]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board
end
