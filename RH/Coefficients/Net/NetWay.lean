module
public import RH.Coefficients.Masks.Embedding
public import RH.Coefficients.Bose.Basic
public import RH.Coefficients.Bose.TapPL
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
variable {R L : Type} [CommRing R]

/-- A temporary extension used only to realize an ordinary decomposition. -/
inductive Way : {X Y : Type} → Bose R L X → Bose R L Y → (X → Y) → Prop
  | refl {X} (T : Bose R L X) : Way T T id
  | mask {X} {T : Bose R L X} (M : Mask) {z : Signal R L X} {f : PL}
      (hr : T.Read z f) (h : ∀ P, M.profile P < f P) : Way T (T.mask M z) Sum.inl
  | trans {X Y Z} {T : Bose R L X} {U : Bose R L Y} {V : Bose R L Z} {e d}
      (h : Way T U e) (h' : Way U V d) : Way T V (d ∘ e)

variable {X Y : Type} {T : Bose R L X} {U : Bose R L Y} {e : X → Y}

theorem Way.embeds (h : Way T U e) : T.Embeds U e := by
  induction h with
  | refl => exact .refl _
  | mask M => exact (embeds_addRows _ M.row).trans (embeds_addTaps _ _ _)
  | trans _ _ ih ih' => exact ih.trans ih'

theorem Way.finite [hx : Finite X] (h : Way T U e) : Finite Y := by
  revert hx
  induction h with
  | refl => intro hx; infer_instance
  | mask => intro hx; infer_instance
  | trans _ _ ih ih' =>
    intro hx
    have := ih
    exact ih'

def Ready (T : Bose R L X) (z : Signal R L X) (f : PL) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (Y : Type) (U : Bose R L Y) (e : X → Y),
     Way T U e ∧ U.Read (Signal.rename e z) (f - PL.const δ)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
