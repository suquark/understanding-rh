module
public import RH.Digits.Corrections.Terminal.ClockRelabel

/-! The entries are read in the order of the labels computed from
the integer input. Equivalences of those labels with the proof's
finite types occur only in the correctness argument. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
open Fan.IntegerPad Arithmetic DigitLabels Resonance Primes NumberField Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {X W E : Type} {n B k : ℕ}

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
  {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa} {C : ℕ}
  (b : Upgrade.Batch Q s C n) (a : SeedBank.Sheet X W E n) (d : BitDeck X E n b.p.B)
  {u : b.base.E ≃ E} {ix : X ≃ b.bank.X} {iw : W ≃ b.bank.W}
  {iy : d.Y ≃ b.bits.Bit} {v : b.bits.Fresh ≃ d.Fresh}
  (packet : a.Links b.bank u ix iw) (bit : d.Links b.bits u ix iy v)

variable {U : ℕ} (hU : widthCoordCost K ≤ U)
  (field : (Fan.fieldCut K U : ℝ) ≤ Realization.Q b.p)
  (e : Tree b.p.B b.p.k) (he : Arithmetic.Correct b.p e)
  (g : Data E) (hg : Displays g u b.base.view)
  (gamma : chartIntegral K (Q.β b.p.r) = (Q.q:ℤ)^b.p.r)

include packet hU field he in
theorem run (iy : d.Y ≃ b.bits.Bit) (t : Digit s) :
    Pass.Exec (ensemble Q.q n a.tokens d.bits (axes a) e)
      (fun z i => b.sensor z (positions b d iw iy i))
      (Pass.entries (chartIntegral K)) (n * (1 / t.R))
      (fun T f y => ∀ i, b.good (positions b d iw iy i) T f (fun x => y x i)) := by
  let h := positions b d iw iy
  let : Fintype (W × Fin n × d.Y) := Fintype.ofEquiv b.Entry h.symm
  have cost : (∑ _ : W × Fin n × d.Y, b.p.tol) ≤ n * (1 / t.R) := by
    refine le_trans (le_of_eq ?_) (b.full_budget t)
    exact Fintype.sum_equiv h _ _ (fun _ => rfl)
  refine Pass.Exec.mono ?_ cost
  refine Pass.ordered_ok (a.tokens.pair ((Labels.fin n).pair d.bits))
    (fun i => Arithmetic.compute Q.q (axes a i.1) e)
    (fun z i => b.sensor z (h i)) (chartIntegral K) (map_zero _)
    (fun _ => b.p.tol) (fun i => b.good (h i)) ?_
  intro i T f
  rw [axes_ok b a packet i.1]
  exact b.one_entry hU field (h i) T f e he

include packet bit he hU field hg gamma in
theorem execute (t : Digit s) (ht : ¬ t.low) :
    let o := table Q.q b.p.r a d e g
    ∃ (T : State) (f : Hom b.start T) (_ : Born f (n * (1 / t.R)))
      (z : T.E → b.Entry → 𝓞 K),
      (∀ w j, Upgrade.Correct Q t b.sz.B T.view (b.lows f)
        (b.bank.w w j ∘ b.back f) (fun x => b.combine t (fun k => z x (w,j,k)))) ∧
      o.Matches ((u.prodCongr v) ∘ f) T.view
        (fun x i => chartIntegral K (z x (positions b d iw iy i))) := by
  intro o
  let h := positions b d iw iy
  obtain ⟨T,f,hf,x,hx,printed⟩ := run b a d packet hU field e he iy t
  refine ⟨T,f,hf,fun y i => x y (h.symm i),?_,?_⟩
  · intro w j
    refine b.correct_table t ht w j f (fun y k => x y (h.symm (w,j,k))) ?_
    intro k
    have row := hx T (.id T) (h.symm (w,j,k))
    change b.good (h (h.symm (w,j,k))) T f (fun y => x y (h.symm (w,j,k))) at row
    rw [h.apply_symm_apply] at row
    exact row
  · have start := parallel g d.data hg bit.grid
    have eq (y : b.start.E) :
        initial Q.q b.p.r a d ((u.prodCongr v) y) = fun i => b.sensor y (h i) :=
      funext (initial_ok b a d packet bit gamma y)
    have done := printed (g.prod d.data) (u.prodCongr v) (initial Q.q b.p.r a d) start eq
    simp only [← show h = positions b d iw iy from rfl,h.symm_apply_apply]
    exact done

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
end
