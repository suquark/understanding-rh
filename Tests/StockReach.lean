import RH.Prices.Supply.Registered
import Lean.Util.FoldConsts
open OAI.NumberTheory.Transcendence.Schanuel
#print axioms TensorHeight.Blocks.decompose
#print axioms TensorHeight.Blocks.library_finite
#print axioms TensorHeight.selected.valid
#print axioms TensorHeight.withdraw
#print axioms TensorHeight.finiteBill.redeem
#print axioms TensorPrice.CertifiedSpan.of_blocks
#print axioms TensorPrice.CertifiedSpan.cheap
#print axioms TensorPrice.BlockTests.combine
#print axioms TensorPrice.aggregate
#print axioms TensorPrice.CertifiedSpan.payment
#print axioms FiniteStock.Direct.root_order
#print axioms TensorPrice.common_bits
#print axioms TensorPrice.Book.Schedule.forbidden

section
open OAI.NumberTheory.Transcendence Tensor TensorPrice
open scoped Pointwise

-- Pin the order of choices. One finite alphabet and one constant cover
-- every n and every H. Each letter is the output of one binary mask.
example {K S : Type} [Field K] (V : Set (Obj K S)) (x : Obj K S) :
    CertifiedSpan x V ↔ ∀ η : ℝ, 0 < η → ∃ A : Alpha K S, A.Finite ∧
      (∀ p ∈ A, 0 < p.1 ∧ p.2 ∈ images V p.1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ H : ℝ, 0 ≤ H →
        DualBound (Words A n) H (η*(H+n)+C) (x^n) := Iff.rfl

example {K S : Type} [Field K] {V : Set (Obj K S)} {x : Obj K S}
    (p : CertifiedSpan x V) (c ε : ℝ) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ A : Alpha K S, A.Finite ∧ A ⊆ Ready V ∧
      ∃ τ : ℕ, ∀ n ≥ τ, DualBound (Words A n) (c*n) (ε*n) (x^n) :=
  p.cheap c ε hc he

example {K S : Type} [Field K] [Finite S] [Nonempty S] {b k m : ℕ}
    {V : Set (Obj K S)} {y : Obj K S}
    (hb : 0 < b) (p : (m,y) ∈ Ready (V^b * {(coin K S)^k})) :
    Single (Ready V) (b*m) y (↑(k*m:ℕ)) := common_bits hb p

example {K S : Type} [Field K] {V : Set (Obj K S)} {A : Alpha K S}
    (sub : A ⊆ Ready V) (n : ℕ) : Words A n ⊆ images V n := Ready.merge sub

example {K S : Type} [Field K] [Finite S] [Nonempty S] {e h c : ℕ}
    {V : Set (Obj K S)} {x : Obj K S}
    (p : CertifiedSpan (x^(e*(h+1))) (V^(e*(h+1)) * {(coin K S)^h})) (he : 0 < e) :
    let b := e*(h+1)
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ Ready V ∧ ∃ τ : ℕ, ∀ n ≥ τ,
      DualBound (Words D (b*n)) ((c:ℝ)*(b*n:ℕ)) (1/(e:ℝ)*(b*n:ℕ)) (x^(b*n)) :=
  p.payment he
end
#print axioms ShortFit.Direct.first_table
#print axioms ShortFit.Direct.finish
#print axioms FiniteStock.Direct.funded_print
#print axioms FiniteStock.Direct.applyOrder

open Lean in
run_cmd do
  let env ← getEnv
  for n in [`OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Spool.first_table,
            `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Request.finish] do
    if env.contains n then throwError "retired table still exported: {n}"
  let p := `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
  for n in #[
      `MaskSum, `MaskSum.single, `MaskSum.test, `MaskSum.times,
      `LinearRows, `LinearRows.times, `Ready.column, `wordLimit,
      `word_union, `word_singleton, `Obj.entrySet, `Obj.capacity,
      `Obj.light_capacity, `Obj.Light.zero, `FiniteHeight.bill, `FiniteHeight.billRat,
      `FiniteHeight.bill_rat, `FiniteHeight.paid,
      `words_zero, `words_empty, `Packets.mono, `AtPrecision, `Runs, `Runs.finite, `Runs.sound, `Runs.direct, `Runs.issue,
      `Splice, `Splice.plan, `splitCopies, `partitionCopies, `letterStart, `issueStart,
      `mask_words, `coin_bits, `fix_bits, `Square.test_blocks, `Bought.block] do
    if env.contains (p ++ n) then throwError "retired comparison still exported: {n}"
  for (x,need) in #[
      (`FiniteStock.Direct.applyOrder, #[`ShortFit.Direct.first_table, `ShortFit.Direct.finish,
        `FiniteStock.Direct.redeem, `FiniteStock.Direct.funded_print, p ++ `CertifiedSpan.of_blocks]),
      (`FiniteStock.Direct.funded_print, #[`FiniteStock.Direct.reserve, `FiniteStock.Direct.repetitions,
        `FiniteStock.Direct.admitted]),
      (`ShortFit.Direct.first_table, #[p ++ `CertifiedSpan.cheap, p ++ `Ready.packets,
        `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.finiteBill.redeem]),
      (`ShortFit.Direct.finish, #[p ++ `BlockTests.combine]),
      (`FiniteStock.Direct.redeem, #[`FiniteStock.Direct.select_column, `FiniteStock.Direct.purchase, p ++ `CertifiedOrder.buy]),
      (`FiniteStock.Direct.purchase, #[`FiniteStock.Direct.root_order, `FiniteStock.Direct.prod_pack,
        `FiniteStock.Direct.extend]),
      (`FiniteStock.Direct.root_order, #[`FiniteStock.Direct.root]),
      (`FiniteStock.Direct.root, #[p ++ `CertifiedSpan.of_blocks,p ++ `Ready.extend,
        p ++ `CertifiedSpan.cheap, p ++ `words_pad]),
      (p ++ `CertifiedSpan.payment, #[p ++ `Ready.recode, p ++ `CertifiedSpan.cheap]),
      (p ++ `Ready, #[p ++ `images]),
      (p ++ `images, #[p ++ `Mask]),
      (p ++ `Ready.merge, #[p ++ `Mask.tensor, p ++ `word_induction]),
      (p ++ `Ready.packets, #[p ++ `Mask.res]),
      (p ++ `aggregate, #[p ++ `word_insert, p ++ `words_light, p ++ `DualBound.mul]),
      (p ++ `Ready.recode, #[p ++ `common_bits, p ++ `AtOne.mul]),
      (p ++ `common_bits, #[p ++ `Single.of_columns, p ++ `shared_slices, p ++ `Mask.reindex]),
      (p ++ `Book.Schedule.forbidden, #[p ++ `Square.test_of_words, p ++ `CertifiedSpan.payment,
        p ++ `Ready.merge, p ++ `DualBound.mono]),
      (p ++ `BlockTests.combine, #[p ++ `aggregate]),
      (p ++ `tx_sum, #[p ++ `sum_at, p ++ `CertifiedSpan.of_blocks, p ++ `BlockTests.of_single])
    ] do
    let some row := env.find? x | throwError "missing proof {x}"
    let some body := row.value? (allowOpaque := true) | throwError "missing body {x}"
    for n in need do
      unless body.getUsedConstantsAsSet.contains n do throwError "missing {n} at {x}"
  logInfo "Fixed alphabets, direct packing, issue redemption and the remaining use of CertifiedSpan.payment checked."
