module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Edges.Defs
public import RH.Tensor.Cost.Price
import RH.Prices.Rules.Defs
import RH.Prices.Rules.Basic
import RH.Prices.Rules.Soft
import RH.Tensor.Cost.Basic
import RH.Tensor.Crossing.Integral

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

variable {K : Type} [Field K]
abbrev W (K X : Type) [Field K] := wire X K
abbrev wl {S : Type} := @Layout.wire S
abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

variable {X Y R : Type}

structure Cut (K X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K

def Cut.eval [Fintype R] (f : Cut K X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

/-! Recover the two equality tests on the actual finite sets of partitions. -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions

theorem shifted (H E P M : ℕ) (size : P+M = 2*(H+E)) :
    ∃ (f : Cut K ↥(states H) ↥(states E) (Crossing.Channel P))
      (g : Cut K ↥(states H) ↥(states E) (Crossing.Channel M)),
      tmul (W K ↥(states H)) (W K ↥(states E)) = f.eval + g.eval ∘ rev := by
  refine ⟨⟨fun i a k => Crossing.firstRow H E i a k, fun j b k => Crossing.firstCol H E j b k⟩,
    ⟨fun i b k => Crossing.secondRow H E i b k, fun j a k => Crossing.secondCol H E j a k⟩, ?_⟩
  funext ⟨⟨i,j⟩,a,b⟩
  by_cases he : a = b <;> by_cases he' : i = j <;>
    simpa [W, wire, Cut.eval, rev, he, he'] using congrArg (Int.cast : ℤ → K)
      (Crossing.integral_eq H E P M size i j a b)

/-! ## A charge calculus (compare TP) -/

theorem w_ne (X : Type) [Nonempty X] : W K X ≠ 0 := by
  intro h
  let x : X := Classical.ofNonempty
  simpa [W, wire] using congrFun h (x,x)

theorem tmul_ne {T : X → K} {U : Y → K} :
    tmul T U ≠ 0 ↔ T ≠ 0 ∧ U ≠ 0 := by
  simp [Function.ne_iff, exists_and_right, exists_and_left]

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
