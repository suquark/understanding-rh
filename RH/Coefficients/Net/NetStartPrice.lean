module
public import RH.Coefficients.Net.NetStart
public import RH.Coefficients.Net.NetAdvance
/-! The same finite reference occurs on both sides of the comparison.
It is fixed by the list of seeds, before any request on the old rows. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board
open Filter Paper Panel
open scoped Classical
variable {Ω : Type*} {G : Filter Ω} {R K L I α : Type} [CommRing R] [Field K]
  {p : ℕ} (C : Tables G R K L p) (T : Bose R L I) (S : Finset (Seed T p))
  [Finite I] (hp : 0 < p)

include hp in
theorem start_reference (hb : 0 ≤ C.D.beta) :
    ∃ r : ℝ, (∀ {α : Type} [Finite α] (M : α → Mask) (x : α → Signal R L I),
      (start C T S).ask M x = C.hot.run (T.masks M x) + value G r) ∧
        C.cold.run (start C T S).low = C.cold.run T + value G r := by
  refine ⟨bill (fun i : S => i.val.mask hp) C.t,?_,?_⟩
  · intro α _ M x
    rw [ask,start_high]
    have matchRows (i : α) : Signal.rename (rows I S)
        (Signal.rename (start C T S).inc (x i)) = Signal.rename Sum.inl (x i) := by
      rw [Signal.rename_rename]
      exact congrArg (fun f => Signal.rename f (x i)) (funext fun _ => rfl)
    rw [(run_whole T S 0 hp C.hot).2 M _ _ matchRows,C.hot.swap]
    simpa only [Signal.rename_C] using
      price_seeds T S 0 hp C.hot (T.masks M x) le_rfl C.lh C.fh
  · rw [start_low,(run_whole T S C.D.beta hp C.cold).1]
    exact price_seeds T S C.D.beta hp C.cold T hb C.lc C.fc

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board
end
