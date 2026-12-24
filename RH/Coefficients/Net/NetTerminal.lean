module
public import RH.Coefficients.Net.NetBoard
public import RH.Coefficients.Score.SplitSystem
public import RH.Coefficients.Grading.SectorFamilyReadout

/-! Every seed supplies its original two summands on the old rows.
The private pair uses the two rescaled places, lowered by β at the
cold price. The loss counts the seeds once. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board
open OAI.NumberTheory.Transcendence Tensor
open Filter Paper Panel Score PriceDescent.Window
open scoped Classical
variable {Ω : Type*} {G : Filter Ω} {R K L I X : Type} [CommRing R] [Field K]
    {p : ℕ} {T : Bose R L I} {S : Finset (Seed T p)} {C : Tables G R K L p}

theorem terminal (B : Board C S X) [Finite X] [Finite I] [Finite L] [CharZero K]
    [hp : Fact p.Prime]
    (hot : Family G C.P (id : Plane → Plane)) (cold : Family G C.H (id : Plane → Plane))
    (cover : hot.Covers cold 0) (hc : IsNonarchimedean C.H)
    (eh : C.hot = (hot.readout C.D.φ C.t C.hs.ultra (L := L)))
    (ec : C.cold = (cold.readout C.D.φ C.t hc (L := L))) :
    C.hot.run B.high ≤ C.cold.run B.low +
      value G ((Nat.card S:ℝ) * ((p:ℝ)-1) * C.D.beta / C.t) := by
  let loc (a : Pair) := Score.shift (-C.D.beta) (a.rescale p)
  have recover (a : Pair) : a = Pair.mk (loc a).site ((p:ℝ) * ((loc a).b+C.D.beta)) := by
    have nz : (p:ℝ) ≠ 0 := (Nat.cast_pos.mpr hp.out.pos).ne'
    simp [loc,Pair.rescale,mul_div_cancel₀ _ nz]
  have join (i : S) : B.lift i.val.u + B.lift i.val.v = Signal.C i.val.x := by
    rw [lift,lift,← map_add,← i.val.eq,Signal.rename_C]
  have bound := Box.system_price hot cold cover C.hs B.W.T B.W.ρ B.W.γ B.W.valid
    (fun i : S => loc i.val.A) (fun i : S => loc i.val.B) (fun i => i.val.x) B.U B.pin
    (fun i => i.val.h) (fun i => i.val.A) (fun i => i.val.B)
    (fun i => B.lift i.val.u) (fun i => B.lift i.val.v) join
    (fun i => B.zero_pay i.val.u) (fun i => B.zero_pay i.val.v)
    (fun d i => (B.old d).taps i.val.hu) (fun d i => (B.old d).taps i.val.hv)
    (fun i => recover i.val.A) (fun i => recover i.val.B)
  have shift_back (a : Pair) : Score.shift C.D.beta (loc a) = a.rescale p := by
    simp [loc,Score.shift,Pair.rescale]
  have base : B.W.atScale 0 = B.W.T := by simp [Weighted.atScale,tilt]
  rw [eh,ec]
  change hot.bose C.D.φ C.t B.high ≤ cold.bose C.D.φ C.t B.low + _
  simpa only [high,low,table,z,base,shift_back,neg_zero,shift_zero] using! bound

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board
end
