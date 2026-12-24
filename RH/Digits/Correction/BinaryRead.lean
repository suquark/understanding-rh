import RH.Digits.Correction.OneRead
import RH.Digits.Multiplicity.OneFan
import RH.Digits.Correction.BinaryReadCost

/-!
Interpret the integer rules in the price comparison. The geometric
direction (s,r) corresponds to a vector of the original Euclidean plane.
Each residue is one label in the additive group of a finite ring.
The coefficient field need not change when the exponent changes.
-/

namespace UniformDigits.BinaryRead

open OneFan (Point)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter
noncomputable section

variable {Ω : Type*} {μ : Filter Ω} {I : Type} {q : ℕ} [Fact q.Prime]
  {J : Ice μ (ZMod q)} {V : View Plane I}

def vec (p : Point) : Plane := !₂[p.1,p.2]

theorem vec_eta (P : Plane) : vec (P 0, P 1) = P := by
  ext i
  fin_cases i <;> rfl

private theorem endpoint {X : Cell}
    (h : PositiveRead.Spoke (fun p => X.support (vec p))) :
    ∃ a, X = Cell.seg a := by
  obtain ⟨u,hu⟩ := h
  dsimp only at hu
  refine ⟨vec u,?_⟩
  have eq (P : Plane) : X.support P = (Cell.seg (vec u)).support P := by
    rw [←vec_eta P, hu (P 0, P 1), Cell.support_seg, plane_inner]
    rfl
  exact le_antisymm ((Cell.support_le_support ..).mp (fun P => (eq P).le))
    ((Cell.support_le_support ..).mp (fun P => (eq P).ge))

private theorem two_residues (e : ℕ) {U W Y Z : Cell} {x y z b : I → ℤ}
    (hx : Available J V U x) (hy : Available J V W y)
    (hz : Available J V Y z) (hb : Available J V Z b)
    (hl : PositiveRead.Spoke (fun p => W.support (vec p)))
    (hr : PositiveRead.Spoke (fun p => Z.support (vec p)))
    (h : ∀ i, (x i + y i) % (q:ℤ)^e = (z i + b i) % (q:ℤ)^e)
    (cover : ∀ p, max (W.support (vec p)) (Z.support (vec p)) ≤
      max (min (U.support (vec p)) (W.support (vec p)))
        (min (Y.support (vec p)) (Z.support (vec p)))) :
    Available J V (W ⊔ Z) (fun i => (x i + y i) % (q:ℤ)^e) := by
  obtain ⟨a,rfl⟩ := endpoint hl
  obtain ⟨c,rfl⟩ := endpoint hr
  let cast : ℤ → ZMod (q^e) := fun a => a
  have eq : (cast ∘ x) + (cast ∘ y) = (cast ∘ z) + (cast ∘ b) := by
    funext i
    apply ZMod.val_injective
    apply (Nat.cast_injective (R := ℤ))
    simp only [Pi.add_apply, Function.comp_apply, cast, ← Int.cast_add, ZMod.val_intCast, Nat.cast_pow]
    exact h i
  have hit := Available.both_sides (hx.map cast) (hy.map cast) (hz.map cast) (hb.map cast)
      eq (fun P => by simpa only [vec_eta] using cover (P 0, P 1))
  refine (hit.map (fun a => (a.val : ℤ))).congr ?_
  intro i
  simp only [Pi.add_apply, Function.comp_apply, cast, ← Int.cast_add, ZMod.val_intCast, Nat.cast_pow]

/-- A single interpretation for every row, position and lane. -/
def rules (J : Ice μ (ZMod q)) (V : View Plane I) : PositiveRead.Rules Cell I q where
  support U p := U.support (vec p)
  hull U W := U ⊔ W
  support_hull U W p := by rw [Cell.support_sup]; rfl
  read U x := Available J V U x
  const U a := Available.of_holds J (fun v _ => View.holds_const _ v a)
  localOp hx hy f := Available.compute hx hy f
  shrink hx h := Available.shrink hx (fun P => by simpa only [vec_eta] using h (P 0, P 1))
  merge := Available.merge
  residue := two_residues

theorem support (J : Ice μ (ZMod q)) (V : View Plane I) (U : Cell) (p : Point) :
    (rules J V).support U p = U.support !₂[p.1,p.2] := rfl

theorem readPoint (J : Ice μ (ZMod q)) (V : View Plane I) {x : I → ℤ} {w : Plane}
    (h : V.center.Holds w x) : (rules J V).read (Cell.seg w) x :=
  Available.at_site J h

theorem readVertices (J : Ice μ (ZMod q)) (V : View Plane I) {U : Cell} {x : I → ℤ}
    (h : V.center.HoldsOn U.vertices x) : (rules J V).read U x := by
  apply Available.of_holds
  simpa only [Cell.hull_vertices] using (View.holdsOn_hull_iff.mpr h)

theorem readLater (J : Ice μ (ZMod q)) {W : View Plane I}
    (before : V ≤ W) {U : Cell} {x : I → ℤ}
    (h : V.center.HoldsOn U.vertices x) : (rules J W).read U x :=
  readVertices J W (h.mono (View.center_mono before))

end
end UniformDigits.BinaryRead
