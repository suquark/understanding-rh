module
public import RH.Prices.Rules.Reveal

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis.GridReveal

namespace SquareCopy
variable {K S P Q A X : Type} [Field K] [Fintype P] [Nonempty P] [Fintype Q]
  [Finite X] [Finite A] [Nonempty A] [DecidableEq A] {k m p e : ℕ} [Fact p.Prime]
local notation "M" => p^(e+1)

omit [Finite A] in
theorem transfer_raw (v : A ↪ Word k m)
    (hn : (Fintype.card P + Fintype.card Q)*m < M) (unit : (p:K) ≠ 0)
    (L : Layout S X) (T : X → K) (x : X → A) (a : P → S) (b : Q → S)
    (hx : ∀ i : P, ∀ j l, T j ≠ 0 → T l ≠ 0 → L.rel (a i) j l → x j = x l) :
    let I := Ticket P Q k m M
    let U (z : X × (Q → A)) := if ∀ i, z.2 i = x z.1 then T z.1 else 0
    (L.prod (Layout.shared (Sum.elim a b) I)).Res (tmul T (shared (P ⊕ Q) I K))
      ((L.prod (Layout.shared b A)).prod (Layout.shared a A)) (tmul U (shared P A K)) := by
  intro I U
  let o : P := Classical.ofNonempty
  let Y := (X × (Q → A)) × (P → A)
  let Z := (P ⊕ Q) → I
  let : Fintype I := by unfold I Ticket Batch Row Tone; infer_instance
  let : Fintype Z := by unfold Z; infer_instance
  let D := Layout.shared (Sum.elim a b) I
  let N := (L.prod (Layout.shared b A)).prod (Layout.shared a A)
  choose readAt localRead readLive using fun i : P =>
    extract L (a i) (fun j l => T j ≠ 0 ∧ x j = l)
      (by rintro j l _ _ ⟨hj,rfl⟩ ⟨hl,rfl⟩; exact hx i j l hj hl)
  let G (z : Y × Z) := coefficient K p e o (v (readAt o z.1.1.1)) (z.2 (.inl o))
  let H (i : P) (z : Y × Z) :=
    old K i (v (readAt i z.1.1.1)) (v (z.1.2 i)) (z.2 (.inl i))
  let J (j : Q) (z : Y × Z) := fresh K j (v (z.1.1.2 j)) (z.2 (.inr j))
  let g (z : Y × Z) := G z * (∏ i, H i z) * ∏ j, J j z
  have pg : (N.prod D).Pure g := by
    refine Layout.Pure.mul (Layout.Pure.mul (Layout.At.pure (s := a o) ?_)
      (Layout.pure_prod (T := H) (s := Finset.univ) ?_))
      (Layout.pure_prod (T := J) (s := Finset.univ) ?_)
    · intro z z' h
      simp only [G,h.2 (.inl o) rfl,localRead o _ _ h.1.1.1]
    · intro i _
      apply Layout.At.pure (s := a i)
      intro z z' h
      simp only [H,h.2 (.inl i) rfl,h.1.2 i rfl,localRead i _ _ h.1.1.1]
    · intro j _
      apply Layout.At.pure (s := b j)
      intro z z' h
      simp only [J,h.2 (.inr j) rfl,h.1.1.2 j rfl]
  let l (z : Y × Z) := (z.1.1.1,z.2)
  have hl : (N.prod D).Local (L.prod D) l := fun _ _ _ h => ⟨h.1.1.1,h.2⟩
  let t := tmul T (shared (P ⊕ Q) I K)
  have assembled : (fun y => ∑ z, t (l (y,z)) * g (y,z)) = tmul U (shared P A K) := by
    funext y
    simp only [l,t,tmul_apply,mul_assoc,← Finset.mul_sum]
    rw [Layout.sum_shared_mul (fun z => g (y,z))]
    by_cases nz : T y.1.1 = 0
    · simp [nz,U]
    have eq (i) : readAt i y.1.1 = x y.1.1 := readLive i _ _ ⟨nz,rfl⟩
    have gg : (∑ i : I, g (y,fun _ => i)) =
        if (∀ i, y.2 i = y.2 o) ∧ (∀ j, y.1.2 j = x y.1.1) then 1 else 0 := by
      simpa only [g,G,H,J,eq,Function.comp_apply,Function.Embedding.apply_eq_iff_eq]
        using contract K o (v (x y.1.1)) (v ∘ y.2) (v ∘ y.1.2) hn unit
    rw [gg]
    have all : (∀ i j, y.2 i = y.2 j) ↔ ∀ j, y.2 j = y.2 o :=
      ⟨fun e j => e j o, fun e j l => (e j).trans (e l).symm⟩
    simp only [U,shared,all]
    split_ifs <;> simp_all only [mul_one,mul_zero]
    tauto
  rw [← assembled]
  exact Layout.res_pull_contract _ hl pg
end SquareCopy
end
