import RH.Digits.Multiplicity.WeightPaidTagTable
import RH.Digits.Fans.BinaryChoiceInput
import RH.Digits.Tables.WeightViewRaw

/-! The local multiplication only needs a first-order exclusion on Band.
The sensor speed and the construction of its observation are separate. -/
namespace UniformDigits.Whole.Tag

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open BinaryCompute Activation NumberField Primes
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {I : Type}

def First (v : Params) (n : ℕ) (π : ∀ j : Index v, I → Weight.Table.Raw (atPosition v j) n)
    (A : View Plane I) (S : Sensors (𝓞 K) I) (w : FinPlace K) (l ρ : ℝ) : Prop :=
  ∀ j : Index v, ∀ b i r,
    (BinaryTag.actual A S w v.m l ρ (BinaryTag.layouts v)).F
      (BinaryTag.cast w.whole I
        (OneCompute.signal (atPosition v j) ((Weight.Table.rawTerms (atPosition v j) n).w b i r ∘ π j)))
      1 (fun _ p => ¬ (OneLine.Scale.ofInput (atPosition v j)).D.box.Band p)

open FiniteCuts FiniteCuts.Tables BinaryTag Finset
open OneFan (Point)
open scoped RealInnerProductSpace
variable {R Ω : Type} [CommRing R] {m : ℕ}

/-- A component has its own failure set. Subtracting the other
components gives a second failure set for the same element. -/
private theorem isolate {κ : Type} [Fintype κ] (d : TagStep.Rules R Point Ω m)
    (hm : 0 < m) {x : κ → R} {D : Ω → Point → Prop} {B : κ → Ω → Point → Prop}
    (all : d.F (∑ i, x i) 1 D) (held : ∀ i, d.F (x i) 0 (B i))
    (sep : ∀ i j, i ≠ j → ∀ t p, B i t p → B j t p → D t p) (i : κ) :
    d.F (x i) 1 D := by
  let E := fun t p => D t p ∨ ∃ j, i ≠ j ∧ B j t p
  have rest : d.F (∑ j ∈ univ.erase i, x j) 0 E :=
    OneFan.sum_mem (Nat.zero_le _) fun j hj => d.weak (held j) fun _ _ h =>
      Or.inr ⟨j, (mem_erase.mp hj).1.symm, h⟩
  have cut := d.add (d.weak all (E := E) fun _ _ h => Or.inl h)
    (d.neg (d.ordinary hm rest))
  rw [← sub_eq_add_neg, sum_erase_eq_sub (mem_univ i), sub_sub_cancel] at cut
  refine d.meet (d.ordinary hm (held i)) cut ?_
  rintro t p hi (h | ⟨j,ne,hj⟩)
  · exact h
  · exact sep i j ne t p hi hj

private theorem component_hold (d : Params) (n : ℕ) (r : Fin n) (k : Rank d) :
    (BinaryView.seed d n).center.HoldsOn (BinaryChoice.cell d ∅ k)
      (fun s => s.component r k) := by
  have sub : (BinaryChoice.cell d ∅ k : Set Plane) ⊆
      BinaryChoice.cell d (BinaryView.given d) k := by
    apply Cell.hull_le.mpr
    exact fun _ h => Cell.mem_hull (by
      simp only [BinaryChoice.points,BinaryInitial.path,Finset.mem_union,Finset.notMem_empty,
        false_or] at h ⊢
      tauto)
  have packet := ((BinaryView.packet d n true k r).subset sub).pair
    ((BinaryView.packet d n false k r).subset sub)
  exact packet.map₂ (BinaryView.mask d n k)
    (fun a c => (d.Γ:ℤ) * (if low d true k then a.1 else if high d false k then a.2 else 0).val +
      (c r).val)

private theorem bit_eq : ∀ x : ZMod 2, (if bit x then (1:ℤ) else 0) = x.val :=
  by decide +kernel

/-- One order-one test per lane suffices for every slot.
The support test is the same one used to read the individual masks. -/
theorem individual {V : View Plane I}
    {S : Sensors (𝓞 K) I} {l ρ : ℝ} {L : ℕ → OneBox.Layout}
    {d : Params} {n : ℕ}
    (π : I → Weight.Table.Raw d n) (old : (Weight.Table.rawView d n).comap π ≤ V)
    (b : Bool) (i : Slot d) (r : Fin n) (w : FinPlace K)
    (all : (actual V S w d.m l ρ L).F (cast w.whole I (fun a => (π a).1.signal r)) 1
      (fun _ p => ¬ (OneLine.Scale.ofInput d).D.box.Band p)) :
    (actual V S w d.m l ρ L).F (cast w.whole I
      (OneCompute.signal d ((Weight.Table.rawTerms d n).w b i r ∘ π))) 1
      (fun _ p => ¬ (OneLine.Scale.ofInput d).D.box.Band p) := by
  let z := fun (k : Rank d) (a : I) => (π a).1.component r k
  have eq : OneCompute.signal d ((Weight.Table.rawTerms d n).w b i r ∘ π) =
      z (Seed.firstRank d b i) := by
    funext a
    change (d.Γ:ℤ) * (if bit ((π a).1.packet b r (Seed.firstRank d b i))
      then 1 else 0) + _ = _
    rw [bit_eq, ←(π a).1.firstBit_eq b i r]
    rfl
  have sum : (fun a => (π a).1.signal r) = ∑ k, z k := by
    funext a
    rw [Finset.sum_apply]
    rfl
  rw [sum, _root_.map_sum] at all
  rw [eq]
  refine isolate (κ := Rank d) _ d.m_pos (B := fun k _ p =>
    (BinaryChoice.cell d ∅ k).support (BinaryChoice.vec p) ≤ 7/8) all ?_ ?_ _
  · intro k
    exact BinaryTag.cell (U := BinaryChoice.cell d ∅ k)
      (((component_hold d n r k).pull_center
        (f := fun a => (π a).1) (fun _ _ _ hh => (old hh.1).1)).subset
          (Cell.vertices_subset _))
  · intro j k ne t p hj hk hp
    have low := (BinaryChoice.cover d (BinaryChoice.vec p) j k ne).elim
      (fun a => a.trans hj) (fun a => a.trans hk)
    rw [Cell.support_seg,BinaryRead.speed,real_inner_smul_left,axis_inner] at low
    have hs := BinaryRead.on_band d hp
    exact (not_lt_of_ge ((le_max_left ..).trans (low.trans (by norm_num : (7:ℝ)/8 ≤ 1)))) hs

end
end UniformDigits.Whole.Tag
