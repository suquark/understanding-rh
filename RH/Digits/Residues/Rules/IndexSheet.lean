module
public import RH.Digits.Residues.Rules.IndexPost

/-! Decode a finite initial segment of natural numbers. A stage can
contain repeated instructions. The completeness argument only needs
each well-formed instruction to occur at all sufficiently late stages. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} {G : Filter Ω}

local instance residues (p : ℕ) [Fact p.Prime] : Encodable (ZMod p) :=
  Encodable.ofEquiv (Fin p) (ZMod.finEquiv p).toEquiv.symm

local instance tableCode : Encodable (PrimeTable p) := by unfold PrimeTable; infer_instance

/-- The last alternative carries the local factors of one matrix. The
same finite test checks locality and the action on the source array. -/
abbrev Form (p : ℕ) [Fact p.Prime] :=
  (PrimeTable p × PrimeTable p) ⊕
    ((Fin 2 → Grid) × ℕ) ⊕
    (Σ ab : PrimeTable p × PrimeTable p, {A : Matrix ab.1 ab.2 // correct ab.1 ab.2 A = true})

def instruction : Form p → Test (PrimeTable p)
  | .inl (a,b) => .both (multiply a b) (combine a b)
  | .inr (.inl (u,d)) => edgePrice p u d
  | .inr (.inr ⟨(a,b),_⟩) => .le (.var b) (.var a)

def inputs (p : ℕ) [Fact p.Prime] (l : ℕ) : List (Form p) :=
  (List.range l).filterMap Encodable.decode

def page (p : ℕ) [Fact p.Prime] (l : ℕ) := Test.all instruction (inputs p l)

theorem inside (i : Form p) :
    ∀ᶠ l : ℕ in atTop, i ∈ inputs p l :=
  (eventually_gt_atTop (Encodable.encode i)).mono fun _ h =>
    List.mem_filterMap.mpr ⟨_,List.mem_range.mpr h, Encodable.encodek i⟩

theorem enforced (a b : PrimeTable p) (h : a.name.val.Res b.name.val) :
    ∀ᶠ l : ℕ in atTop, ∀ y, (page p l).holds 0 y → y b ≤ y a := by
  obtain ⟨A,w⟩ := (checked a b).mpr h
  filter_upwards [inside (.inr (.inr ⟨(a,b),A,w⟩))] with l included y pay
  have le : (Test.le (.var b) (.var a)).holds 0 y :=
    (Test.all_ok ..).mp pay _ included
  exact sub_nonpos.mp ((Test.le_ok ..).mp le)

theorem honest (J : Ice G (ZMod p)) (i : Form p) :
    ∀ᶠ z in G, Reads (J.val z) (instruction i) := by
  rcases i with ⟨a,b⟩|⟨u,d⟩|⟨⟨a,b⟩,A,h⟩
  · refine (sound_multiply J a b).and ?_
    change ∀ᶠ z in G, Reads (J.val z) (combine a b)
    unfold combine
    split
    · exact sound_join J a.code _ _
    · exact Eventually.of_forall fun _ => trivial
  · exact sound_edge J u d
  · filter_upwards [J.restrict ((checked a b).mp ⟨A,h⟩)] with z pay
    exact (Test.le_ok ..).mpr (sub_nonpos.mpr pay)

theorem comply (J : Ice G (ZMod p)) (l : ℕ) :
    ∀ᶠ z in G, Reads (J.val z) (page p l) := by
  classical
  simp only [Reads,page,Test.all_ok]
  exact (eventually_all_finset (inputs p l).toFinset).mpr (fun i _ =>
    honest J i) |>.mono fun _ h i hi => h i (List.mem_toFinset.mpr hi)

noncomputable section
def pool (p : ℕ) [Fact p.Prime] : Filter (Point p) :=
  (atTop : Filter ℕ).bind fun l => Filter.principal {x | Reads x (page p l)}

theorem levels {P : Point p → Prop} : (∀ᶠ x in pool p, P x) ↔
    ∀ᶠ l : ℕ in atTop, ∀ x, Reads x (page p l) → P x := by
  simp only [pool,eventually_bind,eventually_principal,Set.mem_ofPred_eq]

theorem active (i : Form p) : ∀ᶠ x in pool p, Reads x (instruction i) := by
  rw [levels]
  exact (inside i).mono fun _ e _ h => (Test.all_ok ..).mp h i e

end

end ExactPrice.Residue.Room.Length
end
