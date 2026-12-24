import RH.Bounds.PrimePowers.Sensors.RampTicketGrid

/-! A ticket belongs to one node. The old sensor for an auxiliary hit
can therefore be read directly at that node. There is no need to take a
maximum over all possible old centres for the prime. -/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Primes
open NumberField Real Disk.Binary Disk.Binary.Sensor
open RampBand (seed)
open scoped Classical
namespace RampTicket.Step

variable {L : Type} {J t H : ℕ} {core B : Band} {ρ : ℝ}
    {S : Sensors (𝓞 ℚ) L} {z : L → 𝓞 ℚ}
    {V : View Plane L} {v : FinPlace ℚ} {Y : Type} {U : Bose v.whole L Y}

theorem ticket (T : Step J t core B H) (hr : 0 < ρ)
    (radius : ρ ≤ log (readRatio B))
    (past : ∀ a : Piece B, S.Has z (first a))
    {e} (emb : ((S.map v.toWhole).bose V).Embeds U e)
    (req : m J t < v.resPrime.val → BinaryExchange.Primary (m J t) core z ρ v U)
    (i : Fin (count J t ρ (m J t+extra) H + 1)) :
    let r := (T.table hr).ticket (roof J t hr (m J t+extra) H) v.resPrime i
    r.order ≤ v.resPrime.val ∧
      ∃ f, U.Tag v.resPrime.val r.order (Signal.C (v.toWhole ∘ z)) f ∧ r.condition f := by
  have hscan := scan_mem hr i
  have sx := (cut_pos _ _).trans_le hscan.1
  dsimp only [RampGeo.Grid.ticket]
  by_cases hit : v.resPrime ∈ (T.table hr).selected i
  · rw [ite_eq_left hit]
    by_cases main : v.resPrime ∈ core.primes (scan i)
    · have op : (T.table hr).order i v.resPrime = m J t := ite_eq_left main
      rw [op]
      have large := T.large _ hscan _ main
      obtain ⟨f,tag,valid⟩ := req large
      refine ⟨large.le,f,tag,?_⟩
      intro _ P hp near
      have pos := (window J t hr _ _).pos.trans_le hp.1
      have close : |log (P 0)-log (scan i)| ≤ ρ :=
        near.trans (tolerance_step J t)
      exact (slack J t hr (m J t+extra) H (P 0)).trans ((by linarith only [pos] : P 0 / 4 ≤ 3/4 * P 0).trans
        (valid _ sx (core.mem_primes.mp main) P pos close))
    · have op : (T.table hr).order i v.resPrime = 1 := ite_eq_right main
      rw [op]
      obtain ⟨a,ha⟩ := T.old_read _ hscan _ ((Finset.mem_union.mp hit).resolve_left main)
      have tag := emb.tag ((past a).root_at V (v:=v))
      rw [Signal.rename_C] at tag
      refine ⟨v.resPrime.property.one_lt.le,_,tag,?_⟩
      intro _ P hp near
      have pos := (window J t hr _ _).pos.trans_le hp.1
      have pp : 0 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.property.pos
      rw [PL.rescale_apply,Tent.mask_profile]
      have old := first_back a (ha (P 0) pos (near.trans ((tolerance_step J t).trans radius)))
      refine (slack J t hr (m J t+extra) H (P 0)).trans ((le_div_iff₀ pp).mpr ?_)
      rw [mul_comm (P 0) (v.resPrime.val:ℝ)] at old
      exact le_trans (by linarith only [mul_pos pos pp]) old
  · rw [ite_eq_right hit]
    exact ⟨Nat.zero_le _,0,.read (by rw [← Pair.pl_zero]; exact .tap (.center _)),fun hi => (hit hi).elim⟩

end RampTicket.Step
end
