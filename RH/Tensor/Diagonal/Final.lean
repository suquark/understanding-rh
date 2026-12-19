module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Simulation.PhaseABus
public import RH.Tensor.Simulation.PhaseBProfile

public import RH.Tensor.Simulation.Host
public import RH.Tensor.Grammar.GrammarSpec
import Mathlib.Tactic.NormNum

/-!
# Modular tensor diagonal: final step

At any one scale it is impossible to compress both the host slab
and the fixed finite library indexed by the packet count.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Only one slab, used at all processors. -/
def HostCut (s : Scale) (m : ℕ) : Prop :=
  ∀ a : Slab s.arity, a.Small (s.B m) (s.B 100) →
    Nonempty (Grammar.Compression s (peak + 10^10) 100 (fun _ : Unit => a))

/-- One library of all packet counts with one common cost gate. -/
def PacketCut (s : Scale) (m : ℕ) : Prop :=
  ∀ S : ∀ i : Recut.Index s, Slab (Recut.terminals i),
    (∀ i, (S i).Small (s.B m) (s.B 10000)) →
      Nonempty (Grammar.Compression s Recut.recutIndex 10000 S)

def TwoCuts (m : ℕ) : Prop :=
  ∃ s : Scale, HostCut s m ∧ PacketCut s m

def CompressionImpliesPhaseA : Prop :=
  ∀ s : Scale, HostCut s cutSize → ∀ F : Host s, F.Fast →
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)

/-- Both approximations must cover the same input before it is selected. -/
theorem NoCrossing.at_scale (diag : ListedHost) (a : CompressionImpliesPhaseA)
    (b : ∀ s, PacketCut s cutSize → ListedPhase s)
    (s : Scale) (ca : HostCut s cutSize) (cb : PacketCut s cutSize) : False := by
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ca F hF
  obtain ⟨B,Bf,g⟩ := b s cb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this

theorem NoCrossing.of_two_cuts (diag : ListedHost) (a : CompressionImpliesPhaseA)
    (b : ∀ s, PacketCut s cutSize → ListedPhase s)
    (hc : TwoCuts cutSize) : False := by
  obtain ⟨s,ca,cb⟩ := hc
  exact NoCrossing.at_scale diag a b s ca cb

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
