module
public import RH.Digits.Recovery.Signals.LabelFresh
public import RH.Digits.Recovery.Geometry.ExactPulse
public import RH.Digits.Recovery.Circuits.Foundation

/-! The initial labels are all triples ((Y,σ),A) of two length-n residue
vectors and one permutation. A row records Y at each rational point of
kin, σ at each point of controller and A at each point of kin. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Initial

open DigitLabels

def rows (q n : ℕ) [NeZero q] (b : ℚ) : Data (Labels q n) :=
  let a := (DigitLabels.Labels.modular q).vec n
  let d := DigitLabels.Labels.permutations n
  letI := a.eq
  letI := d.eq
  let k := ordered (ExactSites.kin b)
  let s := ordered (ExactSites.controller b)
  let left : Data ((Fin n → ZMod q) × Equiv.Perm (Fin n)) :=
    ⟨a.pair d,block (a.pair d) k Prod.fst ++ block (a.pair d) s Prod.snd⟩
  left.prod ⟨a,block a k id⟩

def pairZ {q n : ℕ} (l : Fin n) (e : Labels q n) : ℤ × ℤ :=
  ((e.1.1 l).val,(e.2 l).val + (q : ℤ) * (e.1.1 l).val)

def index {q n : ℕ} (e : Labels q n) : Equiv.Perm (Fin n) := e.1.2

theorem rows_ok {q n : ℕ} [Fact q.Prime] (p : Params q) {b : ℚ} (h : (b:ℝ) = p.B) :
    Shows (rows q n b).cols (start p n).view := by
  let a := (DigitLabels.Labels.modular q).vec n
  let d := DigitLabels.Labels.permutations n
  let := a.eq
  let := d.eq
  let k := ordered (ExactSites.kin b)
  let s := ordered (ExactSites.controller b)
  have hk : ∀ z, (∃ x ∈ k, ExactSites.point x = z) ↔ z ∈ p.Kinsites := by
    intro z
    rw [← ExactSites.kin_spec h]
    simp only [k,ordered_mem,Finset.mem_image]
  have hs : ∀ z, (∃ x ∈ s, ExactSites.point x = z) ↔ z ∈ p.Ssites := by
    intro z
    rw [← ExactSites.controller_spec h]
    simp only [s,ordered_mem,Finset.mem_image]
  have left := (copies (a.pair d) Prod.fst k _ hk).join
    (copies (a.pair d) Prod.snd s _ hs)
  exact (left.pull Prod.fst).join ((copies a id k _ hk).pull Prod.snd)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Initial
end
