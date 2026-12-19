module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Addition.Invariant
import RH.Digits.Labels.Representation
import RH.Digits.Labels.CenteredPrice
import RH.Digits.Arithmetic.Residue
import RH.Geometry.Width.Width

/-!
# Initializing with output labels

We set the outputs `y` by concatenating two blocks: the first `m` digits
and a box of `plan.extra` further digits. The alphabet is the product of the
two blocks (over all lanes), and we hold the pair at each anchor.

For the hypothetical read appearing in the ledger, initially we just read
the first block. The price can be evaluated directly on this diagonal,
with the extra block as an independent factor. We keep all the final
copies present (in the manuscript's assembly estimate, one keeps just
the extra block). As `y` is a faithful encoding, this just means holding
the two blocks at the final site as well.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)

section label

variable (plan : Plan) (m n : ℕ)

/-- Two blocks of fresh digits. -/
private abbrev Label : Type :=
  (Fin n → ZMod (Q.q ^ m)) × (Fin n → ZMod (Q.q ^ plan.extra))

variable {n}

private noncomputable def joinNat (a : ZMod (Q.q ^ m)) (b : ZMod (Q.q ^ plan.extra)) :=
  a.val + Q.q ^ m * b.val

private lemma join_lt (a : ZMod (Q.q ^ m)) (b : ZMod (Q.q ^ plan.extra)) :
    joinNat Q plan m a b < Q.q ^ (m + plan.extra) := by
  rw [joinNat, pow_add, add_comm]
  have h := Nat.mul_le_mul_left (Q.q ^ m) (Nat.succ_le_of_lt b.val_lt)
  rw [Nat.mul_succ] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left a.val_lt _) h

private noncomputable def joined (i : Fin n) (t : Label Q plan m n) : 𝓞 K :=
  Q.rep (m + plan.extra) (joinNat Q plan m (t.1 i) (t.2 i) : ZMod (Q.q ^ (m + plan.extra)))

private lemma red_joined (t : Label Q plan m n) (i : Fin n) :
    Q.red m (joined Q plan m i t) = t.1 i := by
  unfold joined
  rw [← Q.trunc_red (Nat.le_add_right m (plan.extra)), Q.red_rep, map_natCast, joinNat,
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private lemma joined_injective : Function.Injective
    (fun t : Label Q plan m n => fun i => joined Q plan m i t) := by
  intro t u h
  have h₀ : t.1 = u.1 := by
    funext i
    rw [← red_joined, ← red_joined, show joined Q plan m i t = joined Q plan m i u from congrFun h i]
  refine Prod.ext h₀ ?_
  funext i
  have e : joined Q plan m i t = joined Q plan m i u := congrFun h i
  have he := congrArg (fun z => (Q.red (m + plan.extra) z).val) e
  simp only [joined, Q.red_rep, ZMod.val_natCast, Nat.mod_eq_of_lt (join_lt ..)] at he
  rw [joinNat, joinNat, h₀] at he
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos Q.prime_q.pos m)
    (Nat.add_left_cancel he))

private lemma joined_width (i : Fin n) (t : Label Q plan m n) :
    WidthLE (joined Q plan m i t) (outputWidth Q plan m) := by
  unfold joined outputWidth
  rw [← Nat.cast_add]
  exact Q.width_rep _ _

variable (n)

/-- Diagonal product, with a given set of holdings. -/
private def diagonal (a : Finset Plane) : View Plane (Label Q plan m n) :=
  (View.copies a id).prod (View.copies a id)

private def emptyLows : Empty → Low Q (Label Q plan m n) := Empty.elim

variable (a : Finset Plane)

private lemma rel_diagonal (u : Plane) (x y : Label Q plan m n) :
    (diagonal Q plan m n a).rel u x y ↔ (u ∈ a → x = y) := by
  simp only [diagonal, View.rel_prod, View.rel_copies, id_eq, Prod.ext_iff, imp_and]

private lemma final_diagonal :
    (diagonal Q plan m n a).withFinal (emptyLows Q plan m n) (joined Q plan m) =
      diagonal Q plan m n (insert finalSite a) := by
  ext
  simp only [View.withFinal, View.rel_sup, View.rel_withLows, rel_diagonal,
    IsEmpty.forall_iff, and_true, View.rel_copy, (joined_injective Q plan m).eq_iff,
    Finset.mem_insert, or_imp]
  exact and_comm

end label

private lemma span_mass (a : Finset Plane) :
    (Profile.span a).mass = (Cell.hull a).width :=
  (Cell.width_eq_angular _).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
