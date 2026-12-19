module
public import RH.Digits.Residues.Rules.IndexSheet
public import RH.Bounds.Reading.Extension
public import RH.Certificates.Detection.RationalWidthMove

/-! Use the common rational mesh. Every fixed finite list of rational
sites is stationary at all sufficiently large levels. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

open Heat Topology
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

abbrev gridAt (n : ℕ) := mesh (PriceDescent.Named.Joint.period n)

def scans (p : ℕ) [Fact p.Prime] : Filter (ℕ × Point p) :=
  (atTop : Filter ℕ).bind fun n => (pool p).map fun x => (n,x)

lemma scanning {P : ℕ × Point p → Prop} : (∀ᶠ z in scans p, P z) ↔
    ∀ᶠ n : ℕ in atTop, ∀ᶠ x in pool p, P (n,x) := by
  simp only [scans,eventually_bind,eventually_map]

def readAt (z : ℕ × Point p) (x : PriceDescent.Live (ZMod p) Plane) :=
  z.2 (send (RationalOnly.site z.1) x)

variable {X : Type} [Finite X]

lemma indexed {n : ℕ} (L : Layout Plane X) {c : RawCode} (e : Fin c.n ≃ X)
    (h : c.layout = (L.map (gridAt n)).comap e)
    (T : X → ZMod p) (ht : T ≠ 0) {v : Fin c.n → ZMod p} (hv : v ≠ 0)
    (eq : v = T ∘ e) :
    (column c v hv).name = send (RationalOnly.site n) (Live.of L T ht) := by
  apply Subtype.ext
  rw [column_ok,h,Layout.map_comap,←Layout.map_comp]
  refine Raw.obj_eq.mpr (.inl ⟨e,?_,fun i => congrFun eq i⟩)
  exact fun _ _ _ h => h

lemma represented (n : ℕ) (x : PriceDescent.Live (ZMod p) Plane) :
    ∃ a : PrimeTable p, a.name = send (RationalOnly.site n) x := by
  obtain ⟨r,ht,rfl⟩ := Live.exists_raw x
  obtain ⟨c,e,h,_,_⟩ := RawCode.represents (RingEquiv.refl ℚ) (r.lay.map (gridAt n)) 0
  have hne : r.val ∘ e ≠ 0 :=
    fun h => ht (funext fun i => by simpa using congrFun h (e.symm i))
  exact ⟨_,indexed r.lay e h r.val ht hne rfl⟩

end ExactPrice.Residue.Room.Length
end
