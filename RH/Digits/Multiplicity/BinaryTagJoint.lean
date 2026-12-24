import RH.Digits.Multiplicity.BinaryTagSeed
import RH.Bounds.PrimePowers.High.Statement

/-!
From a closed strip in each finite test to one common path of
masks for every lane. The finite logarithmic cover depends on the place
but is chosen before the error allowance is distributed. No restriction
to a proper cone of directions is made.
-/

namespace UniformDigits.BinaryTag

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open FiniteCuts FiniteCuts.Tables Activation NumberField Real Primes
open scoped RealInnerProductSpace Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {I : Type}
    {V : View Plane I} {S : Sensors (𝓞 K) I} {v : FinPlace K}
    {m n : ℕ} {l ρ : ℝ} {L : ℕ → OneBox.Layout}
    {core : Band}

theorem first (z : Plane) : firstCoord z = z 0 := axis_inner z

/-- Each closed interval contributes finitely many left endpoints. -/
theorem cover {B : Band} {R X : Type} [CommRing R]
    {T : Catalogue R I X} {f : I → R} (hp : 0 < T.p)
    (localProof : ∀ a ∈ B.intervals, Secured T T.p m f firstCoord (cellWindow T.p ρ a)) :
    Secured T T.p m f firstCoord (near B T.p ρ) := by
  have all (U : Finset (ℝ × ℝ)) (sub : U ⊆ B.intervals) :
      Secured T T.p m f firstCoord (⋃ a ∈ U, cellWindow T.p ρ a) := by
    induction U using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      intro r
      apply Can.base
      refine ⟨Pair.pl 0, ?_, fun _ h => h.elim⟩
      rw [Signal.rename_C]
      exact .read (.tap (Bose.Taps.center _))
    | @insert i J _ ih =>
      have h := localProof i (sub (Finset.mem_insert_self ..))
      have k := ih ((Finset.subset_insert ..).trans sub)
      apply (h.merge k).restrict
      rintro t ht
      obtain ⟨a,ha,hat⟩ := Set.mem_iUnion₂.mp ht
      rcases Finset.mem_insert.mp ha with rfl|hv
      · exact .inl hat
      · exact .inr (Set.mem_biUnion hv hat)
  exact (all _ (Finset.Subset.refl _)).restrict (near.cover (Nat.cast_pos.mpr hp))

/-- The split lines and half-width are common to all the cells and places. -/
def Lines (m : ℕ) (core : Band) (V : View Plane I) (S : Sensors (𝓞 K) I)
    (y : Fin n → I → ℤ) (ρ : ℝ) : Prop :=
  ∃ L δ, 0 < δ ∧ ∀ l ∈ core.carrier, ∀ v : FinPlace K, m < v.resPrime.val →
    ∀ i, (actual V S v m l ρ L).F (cast v.whole I (y i)) m (OneLine.offLine δ)

variable {y : Fin n → I → ℤ}

theorem Lines.uniform (h : Lines m core V S y ρ) (hρ : 0 < ρ) (hv : m < v.resPrime.val)
    (i : Fin n) :
    Secured (catalogue V S v m) v.resPrime.val m (integer v.whole (y i))
      firstCoord (near core v.resPrime.val ρ) := by
  obtain ⟨L,δ,hd,work⟩ := h
  refine cover (T := catalogue V S v m) v.resPrime.property.pos ?_
  intro a ha
  apply Direct.band (Real.exp_pos _) (cellWindow.ordered ha hρ) hd
  intro t ht r
  obtain ⟨l,hl,hit⟩ := cellWindow.inside ha (Nat.cast_pos.mpr v.resPrime.property.pos) hρ ht
  have j := work l hl v hv i
  change Direct.Test (job V S v m l ρ) m (cuts L) m (MvPolynomial.C (integer v.whole (y i)))
    {p | ¬ |p 0-1| ≤ δ} at j
  apply (j.output r hit le_rfl).map
  intro Y U k ok
  apply On.mono ok
  intro z hz no
  apply no
  change |t⁻¹ * z 0 - 1| ≤ δ
  change |t⁻¹ * firstCoord z - 1| ≤ δ at hz
  rwa [first] at hz

variable [Finite I]

/-- All old sensor rows remain usable after appending any additional
rows. A held row uses the original labels at its stated location. -/
def recipient (V : View Plane I) (S W : Sensors (𝓞 K) I) (v : FinPlace K) (m : ℕ)
    (installed : ∀ j : S.I, W.Has (S.z j) (S.tent j)) :
    Receiver (catalogue V S v m) where
  M := I
  vars := _
  c := id
  U := (W.map v.toWhole).bose V
  given := by
    intro i
    cases i with
    | inl a =>
      exact .read (.tap (.holds (a.property.map (Int.castRingHom v.whole))))
    | inr j => exact (installed j).root_at V

/-- A single extension and path supply all the outputs. The input W
may have extra sensors and need only retain each original sensor of S. -/
theorem Lines.supply (h : Lines m core V S y ρ) (hρ : 0 < ρ)
    (W : Sensors (𝓞 K) I) (installed : ∀ j : S.I, W.Has (S.z j) (S.tent j))
    (v : FinPlace K) (hv : m < v.resPrime.val) {ε : ℝ} (he : 0 < ε) :
    ∃ (Y : Type) (U : Bose v.whole I Y) (e : _ → Y),
      ((W.map v.toWhole).bose V).Path U e ε ∧
      High.CoreTags m core v (fun i => integer (𝓞 K) (y i)) (ρ/2) U := by
  have batch := Secured.joint (h.uniform hρ hv)
  obtain ⟨Y,U,e,path,all⟩ := batch (recipient V S W v m installed) ε he
  refine ⟨Y,U,e,path,?_⟩
  intro i
  obtain ⟨f,tag,above⟩ := all i
  refine ⟨f,?_,?_⟩
  · rw [local_integer]
    exact tag
  intro x hx hit z hz close
  have hm : firstCoord z ∈ near core v.resPrime.val ρ := by
    rw [first]
    exact ⟨hz,x,hx,hit,close⟩
  have high := above z hm
  rw [first] at high
  linarith only [high,hz]

theorem Lines.joint (h : Lines m core V S y ρ) (hρ : 0 < ρ) :
    High.JointWidth m core V S (fun i => integer (𝓞 K) (y i)) (ρ/2) := by
  refine ⟨half_pos hρ, ?_⟩
  intro W kept v hv ε he
  exact h.supply hρ W kept v hv he

end
end UniformDigits.BinaryTag
