module
public import RH.Tensor.Simulation.RingCodec
public import RH.Tensor.Simulation.RingWeave
public import RH.Tensor.Diagonal.MesoSpec
public import RH.Tensor.Grammar.DSLGrid
import RH.Tensor.Grammar.DSLLogic
import RH.Tactics.Diagonal
import Mathlib.Tactic.NormNum

/-!
There are N addresses and L sites per address. Each of the N*L panels
has one header and three blocks of n terminals. The product of the
arity and the number of sites bounds the number of bits needed to
specify a call. This is the exponent used when adding the errors from
all calls.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost.Front
open Classical
variable {s : Scale}
set_option exponentiation.threshold 6000

abbrev firstBudget := peak + 10^10
abbrev lastBudget := peak - gap / 2

theorem arity_bound (s : Scale) : arity s ≤ s.B firstBudget := by
  diag_bound s [header_len s]

theorem arity_pos (s : Scale) : 0 < arity s :=
  (Nat.mul_pos (by decide : 0 < 3) s.n_pos).trans_le (Nat.le_add_left ..)

theorem cost (s : Scale) : arity s * (s.N*s.L) ≤ s.N * s.B firstBudget := by
  rw [show arity s * (s.N*s.L) = s.N*(s.L*arity s) by ac_rfl]
  exact Nat.mul_le_mul_left _ (by diag_bound s [header_len s])

theorem total (s : Scale) : ∑ _ : Site s, arity s ≤ s.N * s.B firstBudget := by
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,card,mul_comm]
  exact cost s

theorem cards (s : Scale) : Fintype.card (Site s) ≤ s.N * s.B lastBudget := by
  rw [card]
  exact Nat.mul_le_mul_left _ (s.B_mono (by decide : 1000000 ≤ lastBudget))

theorem count (x : s.Input) : Fintype.card (Call s) ≤ 2^(arity s*(s.N*s.L)) := by
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,card,Nat.pow_mul] using
    Fintype.card_le_of_injective _ (query_inj s x)

def Works (slab : Slab (arity s)) (F : Table s) : Prop :=
  ∀ u, slab.value (ask s u) = F.run u

theorem ask_easy (w k : ℕ) :
    (Codec.word (Fin (arity s))).Easy w (invocCodec s).src k (ask s) := by
  have hr : (invocCodec s).Easy w (invocCodec s).src k id := .id _
  intro t
  change Bit _ _ _ (fun u => ask s u t)
  rcases terminal_cases s t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · simp_rw [ask_early]
    exact hr.fst _
  · simp_rw [ask_cable]
    exact hr.snd.apply i j

theorem ask_sum (F : Table s) (u : Invoc s) :
    (∑ v : Invoc s, if ask s v = ask s u then F.run v else 0) = F.run u := by
  simp [(ask_inj s).eq_iff]

theorem host_slab {F : Table s} (h : F.Fast) :
    ∃ a : Slab (arity s), a.Small (s.B cutSize) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := ((fast_invocCodec s).mono (by diag_bound s)).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a,hs.mono (by diag_bound s [arity_bound s]) (by diag_bound s),fun u => ?_⟩
  rw [hv,finsum_eq_sum_of_fintype]
  exact ask_sum F u

theorem expand {F : Table s} {A : Slab (arity s)} (works : Works A F) (x : s.Input) :
    F.val x = ∑ c : Call s, (2:ℝ)^shift s c.1 *
      ((∏ v, A.value (query s x c v) : ℤ) : ℝ) := by
  rw [Fintype.sum_prod_type,Table.val]
  unfold Works at works
  simp only [Table.pinCounts,finsum_eq_sum_of_fintype,Int.cast_sum,Finset.mul_sum,query,works]
  rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost.Front
