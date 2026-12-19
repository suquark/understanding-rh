module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Diagonal.Final
public import RH.Tensor.Diagonal.MesoSpec
import RH.Tensor.Simulation.PhaseAWeave
import RH.Tensor.Simulation.PhaseALoomHost
import RH.Tensor.Simulation.HostCodec
import RH.Tactics.Diagonal
import RH.Tensor.Grammar.DSLGrid
import RH.Tensor.Grammar.DSLLogic
import Mathlib.Tactic.NormNum

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

variable {s : Scale}

set_option exponentiation.threshold 6000

abbrev p := cutSize
abbrev z := peak + 10^10

theorem arity_bound (s : Scale) : s.arity ≤ s.B z := by
  diag_bound s [s.header_len]

theorem total (s : Scale) : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    show Fintype.card s.pid = s.N by simp [Scale.pid, Scale.N]]
  exact Nat.mul_le_mul_left _ (arity_bound s)

abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s z 100 (fun _ : Unit => slab)

variable {slab : Slab s.arity} (c : Comp slab)

abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate

theorem small : (bus c).Small where
  dim := c.dim
  rows := c.records ()
  charge := c.charge ()
  slope := c.slope
  limit := c.limit

theorem bounded : (bus c).Bounded := by
  intro x t ht
  obtain ⟨size,lo,hi⟩ :=
    c.bounds _ (total s) _ _ (s.shift_nonpos t.1.1) t.2 ht
  exact ⟨size.trans (by diag_bound s), lo, hi⟩

def Works (slab : Slab s.arity) (F : Host s) : Prop :=
  ∀ u, slab.value (s.ask u) = F.run u

theorem ask_easy (w k : ℕ) :
    (Codec.word (Fin s.arity)).Easy w s.invocCodec.src k s.ask := by
  have hr : s.invocCodec.Easy w s.invocCodec.src k id := .id _
  intro t
  change Bit _ _ _ (fun u => s.ask u t)
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · simp_rw [s.ask_early]
    exact hr.fst _
  · simp_rw [s.ask_cable]
    exact hr.snd.apply i j

theorem ask_sum (F : Host s) (u : s.Invoc) :
    (∑ v : s.Invoc, if s.ask v = s.ask u then F.run v else 0) = F.run u := by
  simp [s.ask_inj.eq_iff]

theorem host_slab {F : Host s} (h : F.Fast) :
    ∃ a : Slab s.arity, a.Small (s.B p) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono (by diag_bound s)).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a, hs.mono (by diag_bound s [arity_bound s]) (by diag_bound s), fun u => ?_⟩
  rw [hv, finsum_eq_sum_of_fintype]
  exact ask_sum F u

theorem single_host [HasMeso] : CompressionImpliesPhaseA := by
  intro s h F hf
  obtain ⟨a,small_a,ha⟩ := host_slab hf
  obtain ⟨c⟩ := h a small_a
  obtain ⟨P,fast⟩ := Loom.exists_cut (small c).fast
  obtain ⟨sa,v⟩ := (bus c).assemble P (bounded c) (small c).dim c.top c.zero
  refine ⟨P.soup,sa,fast,fun x => ?_⟩
  -- The terminal bits already determine both the pin and the wiring.
  have count : Fintype.card s.Call ≤ 2 ^ (s.arity * s.N) := by
    simpa [Scale.pid, Scale.N, Nat.pow_mul] using Fintype.card_le_of_injective _ (s.query_inj x)
  have expand : F.val x = ∑ u : s.Call, (2:ℝ) ^ s.shift u.1 *
      ((∏ p, a.value (s.query x u p) : ℤ) : ℝ) := by
    rw [Fintype.sum_prod_type, Host.val]
    unfold Works at ha
    simp only [Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
      Scale.query, ha]
    rfl
  rw [v, expand,
    show (1/4 : ℝ) = err 2 by norm_num [err]]
  apply Near.sum_budget (k := s.arity * s.N) (n := s.N * s.B z * s.B 1)
  · intro u _
    exact c.near _ (total s) (s.query x u) _ (s.shift_nonpos u.1)
  · exact Finset.card_univ.le.trans count
  · diag_bound s [arity_bound s]

end PhaseA

public theorem CompressionImpliesPhaseA.paired_calls [HasMeso] :
    CompressionImpliesPhaseA := PhaseA.single_host

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
