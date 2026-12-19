module
public import RH.Certificates.Detection.RationalStage
public import RH.Certificates.Moves.RawBlend
public import RH.Certificates.Moves.RawLabel
public import RH.Certificates.Moves.RawWinData
public import RH.Prices.Station.TrialSize
public import RH.Geometry.Width.WidthRoot

/-! The five requests on rational sites. A certificate of restriction
is part of the input. The only metric test involves two sites.
One integer square root brackets their Euclidean distance. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Certified.RationalRead
namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse

abbrev Pairs := Σ c : RawCode, Fin c.m → Grid
abbrev Request :=
  (RawCode × RawCode × ℕ) ⊕ (RawCode × RawCode) ⊕
  (Pairs × ℚ × ℚ) ⊕
  ((Fin 2 → Grid) × ℕ × ℕ) ⊕ RawWin.Data

namespace Request
def res (c d : RawCode) (a : ℕ) : Request := .inl (c,d,a)
def mul (c d : RawCode) : Request := .inr (.inl (c,d))
def blend (c : RawCode) (u : Fin c.m → Grid) (a b : ℚ) : Request :=
  .inr (.inr (.inl (⟨c,u⟩,a,b)))
def mark (u : Fin 2 → Grid) (k d : ℕ) : Request :=
  .inr (.inr (.inr (.inl (u,k,d))))
def sum (D : RawWin.Data) : Request :=
  .inr (.inr (.inr (.inr D)))

def span (u : Fin 2 → Grid) (d : ℕ) : ℚ × ℚ :=
  let z := (u 0 0 - u 1 0)^2 + (u 0 1 - u 1 1)^2
  let r := RationalWidth.rootDown z (d+1)
  (r,r+1/((d:ℚ)+1))

theorem span_spec (u : Fin 2 → Grid) (d : ℕ) :
    let b := span u d
    let a := dist (Survey.site (u 0)) (Survey.site (u 1))
    (b.1:ℝ) ≤ a ∧ a ≤ b.2 ∧ (b.2:ℝ) - b.1 = Watch.ε d := by
  let z := (u 0 0 - u 1 0)^2 + (u 0 1 - u 1 1)^2
  have eq : dist (Survey.site (u 0)) (Survey.site (u 1)) = Real.sqrt z := by
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),plane_norm_sq]
    unfold z
    push_cast
    rfl
  obtain ⟨l,h⟩ := RationalWidth.root_error z (by unfold z; positivity) (Nat.succ_pos d)
  simp only [span,eq,Watch.ε]
  refine ⟨l,?_,?_⟩
  · push_cast at h ⊢
    exact h
  · push_cast
    exact add_sub_cancel_left _ _

/-- Use the same two rational bounds for original and residue columns. -/
def interval {X : Type} (u : Fin 2 → Grid) (k d : ℕ) (c : X) : Test X :=
  let b := span u d
  .both (.le (.mul b.1 (.log k)) (.var c)) (.le (.var c) (.mul b.2 (.log k)))

def markRow (u : Fin 2 → Grid) (k d : ℕ) : RowCode :=
  interval u k d (RawLabel.label u k)

def emit : Request → Option RowCode
  | .inl (c,d,n) =>
    if RawRestrict.wins c d n then some (.le (.var d) (.var c)) else none
  | .inr (.inl (c,d)) =>
    if live c.coeff && live d.coeff then
      some (.eq (.var (gridProduct c d)) (.plus (.var c) (.var d))) else none
  | .inr (.inr (.inl (⟨c,u⟩,a,b))) =>
    if 0 ≤ a ∧ 0 ≤ b then
      some (.le (.var (RawMove.relocate c (a • c.site + b • u)))
        (.plus (.mul a (.var c)) (.mul b (.var (RawMove.relocate c u))))) else none
  | .inr (.inr (.inr (.inl (u,k,d)))) => some (markRow u k d)
  | .inr (.inr (.inr (.inr D))) =>
    if RawWin.check D then some (RawWin.win D) else none

end Request

structure GroundInput where
  geometry : List Request
  arithmetic : List Issue.Panel

def prefixAt (n : ℕ) : GroundInput :=
  ⟨(List.range n).filterMap Encodable.decode, Issue.panelsThrough n⟩

def GroundInput.grow (q : GroundInput) (n : ℕ) : GroundInput :=
  ⟨q.geometry ++ (prefixAt n).geometry,q.arithmetic ++ (prefixAt n).arithmetic⟩

def requests (q : GroundInput) : List RowCode := q.geometry.filterMap Request.emit

theorem includes {r : RowCode} {c : Request} (h : c.emit = some r) {n : ℕ}
    (b : Encodable.encode c < n) : r ∈ requests (prefixAt n) :=
  List.mem_filterMap.mpr ⟨c,List.mem_filterMap.mpr ⟨_,List.mem_range.mpr b,Encodable.encodek _⟩,h⟩

end ExactPrice.RationalOnly
end
