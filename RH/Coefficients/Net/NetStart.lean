module
public import RH.Coefficients.Net.NetBoard
public import RH.Coefficients.Phase.NetBox

/-! Install the charged U rows in one weighted system. The separate
Z rows and exceptional powers then give the two actual pricing tables. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board
open Filter Paper Score
open scoped Classical

variable {Ω : Type*} {G : Filter Ω} {R K L I : Type} [CommRing R] [Field K]
    {p : ℕ} (C : Tables G R K L p) (T : Bose R L I) (S : Finset (Seed T p))

def initial : Weighted C.D C.P C.t L (I ⊕ S) where
  T := front T S C.D.beta
  ρ := Sum.elim (fun _ => 0) (fun _ => C.D.beta)
  γ := fun _ => 0
  valid i := (payable.zero_rows C.hs (T.tap i)).rename (f:=Sum.inl) C.hs.ultra (fun _ => rfl)

theorem initial_scale (r : ℝ) :
    (initial C T S).atScale r = front T S ((1-r)*C.D.beta) := by
  unfold Weighted.atScale initial tilt front addRows
  congr 1
  · funext i
    rcases i with i | i
    · exact (congrArg (fun b => Score.shift b (T.row i)) (mul_zero r)).trans (Score.shift_zero _)
    · change Score.shift (r*C.D.beta) ⟨0,-C.D.beta⟩ = ⟨0,-((1-r)*C.D.beta)⟩
      ext <;> simp [sub_mul]
      rw [add_comm,sub_eq_add_neg]
  · funext i
    exact (congrArg (fun b => Score.shift b (T.loc i)) (mul_zero r)).trans (Score.shift_zero _)

def start : Board C S (I ⊕ S) where
  W := initial C T S
  j := Sum.inl
  U := Sum.inr
  old r := by rw [initial_scale]; exact T.embeds_addRows _
  free _ := rfl
  pin _ := rfl

theorem start_high : (start C T S).high = whole T S 0 := by
  change Score.Box.system ((initial C T S).atScale 1)
    (fun i : S => i.val.power 0) (fun i : S => i.val.tail 0) (Seed.z T S) = _
  rw [initial_scale,sub_self,zero_mul]
  rfl

theorem start_low : (start C T S).low = whole T S C.D.beta := by
  change Score.Box.system ((initial C T S).atScale 0)
    (fun i : S => i.val.power C.D.beta) (fun i : S => i.val.tail C.D.beta) (Seed.z T S) = _
  rw [initial_scale,sub_zero,one_mul]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board
end
