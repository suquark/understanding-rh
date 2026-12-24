module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Balance.SectorPull
public import RH.Coefficients.Grading.SectorFamilyReadout

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (j : R →+* K)
variable [Finite L]
def coldReadout (t : ℝ) : Readout (plus Z) R L where
  run T := T.reader t Z j
  equiv := by
    intro _ _ _ _ T U e g hl hr ht hk
    rw [reader,reader,Graded.reader_eq,Graded.reader_eq]
    exact ((TrivialFamily.column Z).readout j t (trivAV_ultra K)).equiv T U e g hl hr ht hk

variable (F : Readout G R L)
variable {X Y : Type} [hx : Finite X] [hy : Finite Y]
variable {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε t : ℝ}
variable (row : Ω → Row K) (proj : Filter.map row G = plus Z)
variable {α β : Type} [Finite α] [Finite β]
variable (M : α → Mask) (N : β → Mask) (x : α → Signal R L X) (y : β → Signal R L X)

omit [Finite L] in
/-- A single mask adds its dummy charge on both sides.
Cancel it at that step. Only the excess accumulates along the path. -/
theorem path_return (H : Readout G R L) (path : T.Path U e ε) (ht : 0 < t)
    (lo : Lower F t)
    (hi : ∀ {W : Type} [Finite W] (B : Bose R L W) (A : Mask) {z : Signal R L W} {g : PL},
      B.Read z g → A.profile 0 < g 0 →
      H.run (B.mask A z) ≤ H.run B + value G (A.dummy t + quote t (A.profile - g)⁺))
    {a b : ℝ}
    (h : F.run (U.masks M (fun i => Signal.rename e (x i))) + value G a ≤
      H.run (U.masks N (fun i => Signal.rename e (y i))) + value G b) :
    F.run (T.masks M x) + value G a ≤ H.run (T.masks N y) + value G (b + ε) := by
  revert hx hy
  induction path generalizing b with
  | refl T hε =>
    intro _ _ h
    simp only [Signal.rename_id] at h
    exact h.trans (add_le_add_right (value_le (le_add_of_nonneg_right hε)) _)
  | @mask X T A z g ε hr h₀ hb =>
    intro _ _ h
    have left := parallel_lower F T M x A z lo
    have right := (hi _ A ((T.embeds_masks N y).read hr) h₀).trans
      (add_le_add_right (value_le (add_le_add_right (hb t ht) _)) _)
    rw [commute_readout] at right
    apply cancel_value (d:=A.dummy t)
    rw [add_right_comm]
    refine (add_le_add_left left _).trans (h.trans ((add_le_add_left right _).trans_eq ?_))
    simp only [value_add]
    ac_rfl
  | @trans X Y Y' T U V e d ε δ first _ ih ih' =>
    intro _ _ h
    have := first.finite
    have right := ih' (fun i => Signal.rename e (x i)) (fun i => Signal.rename e (y i))
      (b:=b) (by simpa only [Signal.rename_rename] using h)
    rw [add_comm ε, ← add_assoc]
    exact ih x y right

/-- Pull the ground reading onto the same rows as F before transporting
the comparison back across the shared path. -/
theorem path_backward (path : T.Path U e ε) (ht : 0 < t)
    (lo : Lower F t) (hi : Upper Z j t L) {a b c : ℝ}
    (h : F.run (U.masks M (fun i => Signal.rename e (x i))) + value G (-a) ≤
      pull row proj ((U.masks N (fun i => Signal.rename e (y i))).reader t Z j) +
        value G (-b + c)) :
    F.run (T.masks M x) + value G (-a) ≤
      pull row proj ((T.masks N y).reader t Z j) + value G (-b + c + ε) := by
  let H : Readout G R L := {
    run B := pull row proj (B.reader t Z j)
    equiv T U e g hl hr hn hk :=
      congrArg (pull row proj) ((coldReadout Z j t).equiv T U e g hl hr hn hk) }
  refine path_return F M N x y H path ht lo ?_ h
  intro W _ B D z g hz h₀
  have eq := pull_mono row proj (hi B D hz h₀)
  rw [pull_add,pull_value] at eq
  exact eq

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
