import RH.Digits.Multiplicity.BinaryTagRules
import RH.Bounds.PrimePowers.Sensors.Holds
import RH.Bounds.PrimePowers.Sensors.Mask

/-!
Starting bounds for the actual masks. The catalogue admits a held
integer signal at any centred site and the installed sensor rows.
Each proof of a polygon bound uses its finite vertex list. Each proof
of the band test uses only the finitely many rows with the given signal.
-/

namespace UniformDigits.BinaryTag

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open FiniteCuts FiniteCuts.Tables Activation NumberField Real
open scoped RealInnerProductSpace Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {I : Type}
    {V : View Plane I} {S : Sensors (𝓞 K) I} {v : FinPlace K}
    {m : ℕ} {l ρ : ℝ} {L : ℕ → OneBox.Layout}

/-- Original integer functions carried at specified points. -/
def HeldRow (V : View Plane I) := {a : Plane × (I → ℤ) // V.center.Holds a.1 a.2}

def integer (R : Type) [CommRing R] (z : I → ℤ) : I → R :=
  (Int.castRingHom R) ∘ z

theorem local_integer (v : FinPlace K) (z : I → ℤ) :
    v.toWhole ∘ integer (𝓞 K) z = integer v.whole z := by
  funext i
  change v.toWhole (z i : 𝓞 K) = (z i : v.whole)
  rw [map_intCast]

def catalogue (V : View Plane I) (S : Sensors (𝓞 K) I) (v : FinPlace K) (_m : ℕ) :
    Catalogue v.whole I (HeldRow V ⊕ S.I) where
  p := v.resPrime.val
  label
    | .inl a => integer v.whole a.val.2
    | .inr j => v.toWhole ∘ S.z j
  tag
    | .inl _ => 0
    | .inr _ => 1
  profile
    | .inl a => Pair.pl ⟨a.val.1,0⟩
    | .inr j => (S.tent j).mask.profile.rescale v.resPrime.val

def job (V : View Plane I) (S : Sensors (𝓞 K) I) (v : FinPlace K) (m : ℕ) (l ρ : ℝ) :=
  Planar.job (catalogue V S v m) l ρ


def actual (V : View Plane I) (S : Sensors (𝓞 K) I) (v : FinPlace K) (m : ℕ)
    (l ρ : ℝ) (L : ℕ → OneBox.Layout) :=
  rules (job V S v m l ρ) L m

/-- The pointwise seed, before taking intersections over a polygon. -/
theorem point {w : Plane} {x : I → ℤ} (h : V.center.Holds w x) :
    (actual V S v m l ρ L).F (cast v.whole I x) 0
      (fun _ p => ⟪w,!₂[p.1,p.2]⟫ ≤ 7/8) := by
  let T := catalogue V S v m
  have c : Direct.Given T 0 (integer v.whole x) (Direct.low (Pair.pl ⟨w,0⟩)) :=
    Direct.Given.entry T (.inl ⟨(w,x),h⟩)
  refine Direct.start (Nat.zero_le _) ?_
  refine ⟨_, c, ?_⟩
  intro t ht z hz
  have ht' := (job V S v m l ρ).pos t ht
  change ⟪w,!₂[(coords _).1,(coords _).2]⟫ ≤ 7/8
  rw [plane_coords, real_inner_smul_right, inv_mul_le_iff₀ ht']
  change Pair.pl ⟨w,0⟩ z ≤ 7*t/8 at hz
  simp only [Pair.pl_apply,Pair.apply_def,add_zero] at hz
  linarith only [hz]

theorem cell {U : Cell} {x : I → ℤ} (h : V.center.HoldsOn U.vertices x) :
    (actual V S v m l ρ L).F (cast v.whole I x) 0
      (fun _ p => U.support !₂[p.1,p.2] ≤ 7/8) := by
  let T := catalogue V S v m
  have c (w : Plane) (hw : w ∈ U.vertices) :
      Direct.Given T 0 (integer v.whole x) (Direct.low (Pair.pl ⟨w,0⟩)) :=
    Direct.Given.entry T (.inl ⟨(w,x),h _ hw⟩)
  obtain ⟨A,hA,all⟩ := Direct.Given.family U.vertices (fun j => Pair.pl ⟨j,0⟩) c
  refine Direct.start (Nat.zero_le _) ?_
  refine ⟨A,hA,?_⟩
  intro t ht z hz
  have ht' := (job V S v m l ρ).pos t ht
  change U.support !₂[(coords _).1,(coords _).2] ≤ 7/8
  rw [plane_coords, U.support_eq, Finset.sup'_le_iff]
  intro w hw
  rw [real_inner_smul_right,inv_mul_le_iff₀ ht']
  have hw' := all t z hz w hw
  simp only [Pair.pl_apply,Pair.apply_def,add_zero] at hw'
  linarith only [hw']

end
end UniformDigits.BinaryTag
