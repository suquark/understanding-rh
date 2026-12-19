module
public import RH.Geometry.Sharing.Lanes.PaperPanel
@[expose] public noncomputable section
open Filter
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {Ω : Type*} {α β γ : Type} {G : Filter Ω}
variable {A : α → Ω → ℝ} {B : β → Ω → ℝ} {C : γ → Ω → ℝ} {c d : ℝ}
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
namespace Panel

variable {X Y D : Panel G}

theorem le_eps (h : ∀ ε, 0 < ε → X ≤ Y + value G ε) : X ≤ Y := by
  apply (show ∀ X Y : Panel G, (∀ ε, 0 < ε → X ≤ Y + value G ε) → X ≤ Y from ?_) X Y h
  refine ind ?_
  intro α U
  refine ind ?_
  intro β V h
  rw [le_rows]
  intro a ε he
  obtain ⟨s,hs⟩ := toCosts.mp (h _ (half_pos he)) a _ (half_pos he)
  refine ⟨s,?_⟩
  filter_upwards [hs] with u ⟨b,hb,h⟩
  exact ⟨b,hb,by linarith only [h]⟩

theorem value_cancellable (G : Filter Ω) (c : ℝ) : AddLECancellable (value G c) := by
  intro x y h
  have k := add_le_add_right h (value G (-c))
  simpa only [← add_assoc,← value_add,neg_add_cancel,value_zero,zero_add] using k

theorem value_sub_le : value G (c-d) ≤ X ↔ value G c ≤ X + value G d := by
  rw [← (value_cancellable G d).add_le_add_iff_right,← value_add,sub_add_cancel]

theorem le_repeat (M : ℝ)
    (h : ∀ n : ℕ, n • X ≤ n • Y + value G M) : X ≤ Y := by
  refine le_eps fun ε he => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (M/ε))
  have hp : 0 < n := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hn)
  apply nsmul_le hp
  rw [nsmul_add,nsmul_value]
  exact (h n).trans (add_le_add_right (value_le
    ((div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hn)).le) _)

def Bounded (X : Panel G) := 0 ≤ X ∧ ∃ M : ℝ, X ≤ value G M

theorem Bounded.cancel (hd : Bounded D) : AddLECancellable D := by
  intro X Y h
  obtain ⟨hp,M,hu⟩ := hd
  refine le_repeat M fun n => ?_
  have hi : D + n • X ≤ D + n • Y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,succ_nsmul,←add_assoc,←add_assoc]
      refine (add_le_add_left ih X).trans ?_
      rw [add_right_comm,add_right_comm _ _ Y]
      exact add_le_add_left h _
  rw [add_comm]
  exact (le_add_of_nonneg_left hp).trans (hi.trans (add_le_add_left hu _))

end Panel
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
