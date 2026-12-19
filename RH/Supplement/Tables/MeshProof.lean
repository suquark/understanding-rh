module
public import RH.Supplement.Tables.MeshTarget
public import RH.Supplement.Places.Sensors.SectorJobs
public import RH.Digits.Residues.Survey.ResidueRoster
public import RH.Bounds.PrimePowers.Sector.SectorAims

/-! The program starts with finite labels, integer factors and rational
sensor positions. The mesh is fixed before generating tasks. For any
actual sector of positive degree, its one simultaneous request appears
in the list as soon as the two explicit bounds hold. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Activation Graded NumberField
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels SectorSchema SectorSchema.LinearRow ExactPrice.Offset
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Pullback.Batch

section
variable {X : Type} {m : ℕ} (a : Labels X) (f : Fin m → X → ℕ) (q : Fin m → Grid)

def observations : Data X :=
  ⟨a, (List.finRange m).map fun i => Column.output a (q i) (f i)⟩

theorem observations_show {V : View Plane X}
    (h : Columns.Shows f (Survey.site ∘ q) V) :
    Shows (observations a f q).cols V := by
  intro u x y
  rw [←h]
  constructor
  · intro h' i he
    exact (Column.output_eq _ _ _ _ _).mp (h' _
      (List.mem_map_of_mem (f:=fun i => Column.output a (q i) (f i)) (List.mem_finRange i)) he)
  · intro h' c hc eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact (Column.output_eq _ _ _ _ _).mpr (h' i eq)
end

section
variable {L X I : Type} (a : SectorSchema.Raw L X I)
  (w : Σ _ : ℕ, Deg X I) (s : Finset Nat.Primes) (n : ℕ)

def data := observations (a.table w.1 w.2).labels (a.table w.1 w.2).read (a.grid w.1 w.2)

def packet := jobs (data a w) (a.entries w.1 w.2) s n

def requested (k : ℕ) := (a.level k).flatMap fun w => packet a w s n
end

section
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]
    {L : Type} [Fintype L] (i : ℚ →+* K) (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    (s : Finset Nat.Primes) (t : ℝ) (D : Data L) (hD : Shows D.cols V.center)
    (a : Roster S) (r : (pricedSectors i V S t).LiveTest)

include hD in
theorem generated {τ : ℝ} (ht : 0 < τ) {k b n : ℕ} (large : τ⁻¹ ≤ b)
    (late : a.cutoff r.val ≤ k) (hn : b ≤ n) :
    ∃ j ∈ requested (a.raw D) s n k, j.primes = s ∧
      j.task (Probe.iso K) = (original i V S t r).task s τ n := by
  classical
  let w : Roster.Index S := r.val
  let A : Graded K L (Rows S) (Taps S) := pricedSectors i V S 1
  let d := data (a.raw D) w
  let U := A.sectorView w.1 w.2
  let T := A.sector w.1 w.2
  let z := (a.raw D).entries w.1 w.2
  have nz : T ≠ 0 := r.prop.2
  let : Nonempty (Entry L w.1 w.2) := by
    obtain ⟨x,_⟩ := Function.ne_iff.mp nz
    exact ⟨x⟩
  have fit := a.fits D V 1 hD
  have sh : Shows d.cols U := observations_show _ _ _ (fit.shows w.1 w.2)
  let coeff (x : Entry L w.1 w.2) : ℤ :=
    ∏ j, Rat.integerIndex (((S.bose V).graded 1 1).coeff (x.1 j) (x.2 j))
  have en : z = coeff := by
    funext x
    apply (Int.cast_injective (α:=𝓞 ℚ))
    have h (y : 𝓞 ℚ) : (Rat.integerIndex y : 𝓞 ℚ) = y := Rat.integerIndex.symm_apply_apply _
    simp only [coeff,Int.cast_prod,h]
    exact (fit.entries w.1 w.2 x).symm
  have hz : ∀ x, T x = (z x : K) := by
    rw [en]
    exact Probe.whole i ((S.bose V).graded 1 1).coeff A (integer_coeff i (S.bose V) 1) w.1 w.2
  obtain ⟨j,mem,hp,proj,sz⟩ := emitted d z s n (Probe.iso K) sh
    (A.sectorView_separates w.1 w.2) hz nz (inv_nonneg.mpr ht.le) (large.trans (by exact_mod_cast hn))
  have hit : w ∈ (a.raw D).level k := by
    let := a.order.rows.eq
    let := a.order.taps.eq
    exact Scan.arrived a.order.rows.all a.order.taps.all a.order.rows.cover a.order.taps.cover
      w r.prop.1 late
  refine ⟨j,List.mem_flatMap.mpr ⟨w,hit,mem⟩,hp,Subtype.ext ?_⟩
  refine Prod.ext (congrArg (Finset.image (placeOf (Probe.iso K))) hp) (Prod.ext ?_ ?_)
  · exact (as_named _).symm.trans (congrArg (Obj.map index) proj)
  · rw [en] at sz
    exact sz

end
end ExactPrice.Pullback.Batch
end
