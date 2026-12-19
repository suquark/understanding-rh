module
public import RH.Prices.Fit.FitUnion

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit
variable {K S : Type} [Field K] {Ω : Type*}

open SquareCopy Unify
variable [DecidableEq S]

lemma packet (K : Type) [Field K] {s t : Finset S} (h : (s ∩ t).Nonempty)
    (k : ℕ) (hk : 0 < k) :
    let J := Fin (k*k) → Fin 2
    ∃ I : Type, ∃ _ : Finite I, ∃ _ : Nonempty I,
      Nat.card I ≤ 2^(k*k) * (overhead (Fintype.card ↥(s ∩ t) + Fintype.card ↥t + 1) 2)^k ∧
      (letter K s J * letter K t I).Res (letter K (s ∪ t) J * letter K (s ∩ t) J) := by
  intro J
  have pos : 0 < (2:ℕ) := by decide
  obtain ⟨p,hp,hs,hK⟩ := radix (trivAV_ultra K)
  let r := Fintype.card ↥(s ∩ t) + Fintype.card ↥t + 1
  have hr : 0 < r := Nat.succ_pos _
  let m := 2^k
  have hm : 0 < m := by positivity
  let e := Nat.log p (r*m)
  let N := p^(e+1)
  let I := Ticket ↥(s ∩ t) ↥t k m N
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero N := ⟨(pow_pos hp.pos _).ne'⟩
  have : Nonempty I := by unfold I Ticket Batch Tone SquareCopy.Row; infer_instance
  have : Finite I := by unfold I Ticket Batch Tone SquareCopy.Row; infer_instance
  have hrange : r*m < N ∧ N ≤ 3*(r*m) := power_range hp hs (Nat.mul_pos hr hm)
  have hN : (Fintype.card ↥(s ∩ t) + Fintype.card ↥t) * m < N :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hrange.1
  have word : Nonempty (J ↪ Word k m) := by
    apply Function.Embedding.nonempty_of_card_le
    simp [J,m,Word,pow_mul]
  obtain ⟨v⟩ := word
  refine ⟨I,‹Finite I›,‹Nonempty I›,SquareCopy.count hk pos hrange.2,?_⟩
  exact Unify.join h (e:=e) (p:=p) v hN (by intro zero; simp [zero] at hK)

end ShortFit
end
