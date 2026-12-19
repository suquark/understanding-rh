module
public import RH.Digits.Recovery.Signals.LabelFresh
public import RH.Digits.Comparison.FrameGrid

/-! Enumerate two residue vectors. At the horizontal point, use
the exact integer difference from the accumulated sum. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitLabels
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open ExactSites (Coord point)
variable {X G A B : Type} {n m : ℕ}

abbrev Vec (n m : ℕ) := Fin n → ZMod m

def left (w : Fin n → X → ℤ) (r : ZMod m → ℤ)
    (z : X × Vec n m × Vec n m) (i : Fin n) : ℤ :=
  w i z.1 - (r (z.2.1 i) + r (z.2.2 i))

def appendAxis [DecidableEq A] (d : Data X) (g : Labels G) (N : ℕ)
    (u : X × G × G → A) : Data (X × G × G) :=
  let a := d.labels.pair (g.pair g)
  letI := g.eq
  ⟨a,((d.cols.map (Column.pull Prod.fst) ++
    [Column.output a (ReadFrame.shareQ N 1) (fun z => z.2.1)]) ++
    [Column.output a (ReadFrame.shareQ N 2) (fun z => z.2.2)]) ++
    [Column.output a ![1,0] u]⟩

noncomputable def sites (V : View Plane X) (N : ℕ) (c : X × G × G → B) :=
  ((V.comap Prod.fst ⊔ View.copy (point (ReadFrame.shareQ N 1)) (fun z => z.2.1)) ⊔
    View.copy (point (ReadFrame.shareQ N 2)) (fun z => z.2.2)) ⊔ View.copy axis c

theorem share_entry (N : ℕ) (i : Fin 3) (z : Plane) :
    point (ReadFrame.shareQ N i) = z ↔ z ∈ (ReadFrame.atDepth N).shares i := by
  rw [← ReadFrame.shareQ_exact N i,Finset.image_singleton,Finset.mem_singleton,eq_comm]

theorem share_axis (N : ℕ) : point (ReadFrame.shareQ N 0) = axis := by
  change point ![1,0] = axis
  simp [axis]

theorem appendAxis_ok [DecidableEq A] {V : View Plane X} {d : Data X} (hd : Shows d.cols V)
    (g : Labels G) (N : ℕ) (u : X × G × G → A) (c : X × G × G → B)
    (h : ∀ i j, u i = u j ↔ c i = c j) :
    Shows (appendAxis d g N u).cols (sites V N c) := by
  let := g.eq
  let a := d.labels.pair (g.pair g)
  have he : View.copy (point ![1,0]) u = View.copy axis c := by
    ext z i j
    rw [View.rel_copy,View.rel_copy,h]
    simp [axis]
  unfold sites
  rw [← he]
  exact (((hd.pull Prod.fst).join (one a (ReadFrame.shareQ N 1) (fun z => z.2.1))).join
    (one a (ReadFrame.shareQ N 2) (fun z => z.2.2))).join (one a ![1,0] u)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitLabels
end
