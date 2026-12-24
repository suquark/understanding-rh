import RH.Digits.Holdings.BinaryChoiceView
import RH.Digits.Tables.BinaryComputeTable
import RH.Digits.Multiplicity.BinaryTagJoint
import RH.Digits.Multiplicity.WeightPaid
import RH.Digits.Tables.WeightTableTerms

/-!
Test the bit pairs and the signed sum on one closed strip.
The signal and fan hypotheses are stated before taking a prime. The only
new choices at a prime are the finite-cut witnesses and the masks.
-/

namespace UniformDigits.BinaryTag

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open FiniteCuts FiniteCuts.Tables Activation NumberField Real Primes
open BinaryCompute
open OneFan (Point)
open scoped RealInnerProductSpace Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {I : Type}
    {V : View Plane I} {S : Sensors (𝓞 K) I} {v : FinPlace K}
    {m n : ℕ} {l ρ : ℝ} {L : ℕ → OneBox.Layout}

/-- A read here is a deduction valid under every interpretation of the
read rules extending the original vertex holdings. The pair proof uses
only the support function and holdings in the shared geometry. Its tag
seed below is proved from actual finite-cut certificates. The price
calculation instantiates the read rules separately in BinaryReadOutput. -/
def allReads (V : View Plane I) (q : ℤ) : PositiveRead.Rules Cell I q where
  support U p := U.support (BinaryChoice.vec p)
  hull U W := U ⊔ W
  support_hull U W p := by rw [Cell.support_sup]; rfl
  read U x := ∀ H : PositiveRead.Rules Cell I q,
    (∀ W p, H.support W p = W.support (BinaryChoice.vec p)) →
    (∀ {W : Cell} {y : I → ℤ}, V.center.HoldsOn W.vertices y → H.read W y) →
    H.read U x
  const U c H _ _ := H.const U c
  localOp hx hy f H geom given := H.localOp (hx H geom given) (hy H geom given) f
  shrink hx sub H geom given := H.shrink (hx H geom given) fun p => by
    rw [geom,geom]
    exact sub p
  merge hx hy H geom given := H.shrink (H.merge (hx H geom given) (hy H geom given)) fun p => by
    rw [H.support_hull,geom,geom,geom,Cell.support_sup]
    exact le_rfl
  residue l := fun hx hy hz hu hl hr e cover H geom given => by
    apply H.shrink (H.residue l (hx H geom given) (hy H geom given) (hz H geom given)
      (hu H geom given) ?_ ?_ e ?_)
    · intro p
      rw [H.support_hull,geom,geom,geom,Cell.support_sup]
      exact le_rfl
    · obtain ⟨x,h⟩ := hl
      exact ⟨x,fun p => (geom _ p).trans (h p)⟩
    · obtain ⟨x,h⟩ := hr
      exact ⟨x,fun p => (geom _ p).trans (h p)⟩
    · intro p
      simp only [geom]
      exact cover p

theorem allReads_held {x : I → ℤ} {U : Cell} {q : ℤ}
    (h : V.center.HoldsOn U.vertices x) : (allReads V q).read U x :=
  fun _ _ given => given h


/-- The two horizontal sites control both signs of the first coordinate.
The third site gives the lower bound on the second coordinate. -/
def permutationSites (A : ℝ) : Finset Plane :=
  {!₂[-3*A,0], !₂[3*A,0], !₂[0,-4*A]}

theorem perm_entry {q : ℤ} {s : OneLine.Scale m q} {perm : I → Equiv.Perm (Fin n)}
    {A : ℝ} (hA : s.B^6000 ≤ A) (h : V.center.HoldsOn (permutationSites A) perm) (k b : Fin n) :
    (actual V S v m l ρ L).F (cast v.whole I (OneLine.entry perm k b)) 0
      (fun _ u => s.permSupport u ≤ 7/8) := by
  let d := actual V S v m l ρ L
  have atSite (w : Plane) (hw : w ∈ permutationSites A) :
      d.F (cast v.whole I (OneLine.entry perm k b)) 0
        (fun _ u => ⟪w,!₂[u.1,u.2]⟫ ≤ 7/8) :=
    point ((h _ hw).map fun p => if p b = k then (1:ℤ) else 0)
  have h₁ := atSite !₂[-3*A,0] (Finset.mem_insert_self ..)
  have h₂ := atSite !₂[3*A,0] (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have h₃ := atSite !₂[0,-4*A] (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have two := d.meet h₁ h₂
    (G := fun _ p => -3*A*p.1 ≤ 7/8 ∧ 3*A*p.1 ≤ 7/8) (by
      intro _ p u v
      rw [plane_inner] at u v
      change -3*A*p.1 + 0*p.2 ≤ 7/8 at u
      change 3*A*p.1 + 0*p.2 ≤ 7/8 at v
      exact ⟨by simpa using u, by simpa using v⟩)
  refine d.meet two h₃ ?_
  intro t p a b
  rw [plane_inner] at b
  change 0*p.1 + -4*A*p.2 ≤ 7/8 at b
  rw [OneLine.Scale.permSupport]
  refine le_trans (mul_le_mul_of_nonneg_right hA
    (le_max_of_le_left (mul_nonneg (by norm_num) (abs_nonneg _)))) ?_
  rw [mul_max_of_nonneg _ _ ((pow_nonneg (show 0 ≤ s.B from s.D.layout.B_pos.le) 6000).trans hA)]
  refine max_le ?_ ?_
  · rcases le_total 0 p.1 with h | h
    · rw [abs_of_nonneg h]
      linarith only [a.2]
    · rw [abs_of_nonpos h]
      linarith only [a.1]
  · linarith only [b]

/-- Repeated uses of one label at a given line select the same polynomial variable. -/
def layouts (u : Params) (j : ℕ) : OneBox.Layout :=
  if hj : j ∈ Finset.Ico u.m u.N then
    (OneLine.Scale.ofInput (atPosition u ⟨j,hj⟩)).D else (OneLine.Scale.ofInput u).D

theorem cut_at {D : OneBox.Layout} (j : ℕ) (h : D = L j) (x : I → v.whole) :
    OneFan.Horizontal (D := D) (actual V S v D.m l ρ L) (MvPolynomial.C x)
      (takeLeft v.whole I j x) (takeRight v.whole I j x) := by
  subst D
  exact horizontal _ _ j x

variable {u : Params}

theorem layout_at (u : Params) (j : BinaryCompute.Index u) :
    (OneLine.Scale.ofInput (atPosition u j)).D = layouts u j := by
  unfold layouts
  rw [dite_eq_left j.property]

variable {δ : ℝ}

/-- Sum the actual signed outputs. In the positive branch the selected
input lane depends on the assignment, so we use the permutation entries
before subtracting the unpermuted negative branch. -/
theorem signed_line {I : Type} {R Ω : Type*} [CommRing R] {T : Weight.Table.Terms u n I}
    {d : TagStep.Rules R OneFan.Point Ω u.m} {φ : (I → ℤ) →+* R}
    (hd : δ ≤ (OneLine.Scale.ofInput u).D.layout.χ / 4)
    (pairs : ∀ b i r, d.F (φ (fun a => (T.answer b i r a).z)) u.m
      (fun _ p => ¬ OneFan.Strip (OneLine.Scale.ofInput u).D p))
    (entries : ∀ k r, d.F (φ (OneLine.entry T.π k r)) 0
      (fun _ p => (OneLine.Scale.ofInput u).permSupport p ≤ 7/8)) (k : Fin n) :
    d.F (φ (T.z k)) u.m (OneLine.offLine δ) := by
  let branch := fun (b : Bool) (r : Fin n) => ∑ i, fun a => (T.answer b i r a).z
  have strip (b : Bool) (r : Fin n) :
      d.F (φ (branch b r)) u.m (fun _ p => ¬ OneFan.Strip (OneLine.Scale.ofInput u).D p) := by
    rw [show branch b r = ∑ i, fun a => (T.answer b i r a).z from rfl, _root_.map_sum]
    exact OneFan.sum_mem le_rfl fun i _ => pairs b i r
  have pos := OneLine.permute_line (s := OneLine.Scale.ofInput u) hd (entries k) (strip true)
  have neg := d.weak (strip false k) (E := OneLine.offLine δ) fun _ p hu he => by
    apply hu
    exact he.trans (hd.trans (by linarith only [abs_nonneg (p.1-1),he,hd]))
  have e : T.z k = OneLine.permute T.π (branch true) k - branch false k := by
    funext a
    simp only [Weight.Table.Terms.z, Weight.Table.Terms.signed, OneLine.permute, branch, Pi.sub_apply, Finset.sum_apply]
  rw [e, _root_.map_sub, sub_eq_add_neg]
  exact d.add pos (d.neg neg)

end
end UniformDigits.BinaryTag
