import RH.Tensor.Cost.Sums
import RH.Geometry.Reflection.Twist.TwistLimit
import RH.Geometry.Reflection.Twist.TwistMatching
import RH.Tensor.Wires.Basic
import RH.Prices.Rules.Reveal
import RH.Tensor.Wires.Powers
import RH.Tensor.Wires.Blocks
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Pricing a family after its rows have been partitioned

Tagging a word already pays for every letter at the old sites. The extra
cost of naming its type is governed by the increase in width at the tip.
A word as long as the row list suffices at a cost of two bits per letter.
-/

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis TensorRate Reflection.Mirror Twist
open scoped Classical

noncomputable section
namespace FixedLength

section
variable {K I X : Type} [Field K] {S : Finset Plane} [Nonempty ↥S]

def sites (S : Finset Plane) : Option S → Plane := (Option.elim · tip (ctr S))

end

/- Partition rows by class and charge the exact number of rows in each class. -/

/- Encode the multiplicities by m marks and m-1 separators. -/

abbrev Types (I : Type) (d : ℕ) := Set.range (wordType : (Fin d → I) → I → Fin (d+1))

private lemma type_count (I : Type) [Fintype I] (d : ℕ) :
    Nat.card (Types I d) ≤ (Fintype.card I + d - 1).choose d := by
  let f (w : Fin d → I) : Sym I d := Sym.mk (Finset.univ.val.map w) (by simp)
  have key (w : Fin d → I) (i : I) :
      (wordType w i).val = Multiset.count i (↑(f w) : Multiset I) := by
    simp only [wordType,f,Sym.coe_mk,Nat.card_eq_fintype_card,Fintype.card_subtype,
      Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map,Function.comp_def,eq_comm]
    rfl
  let g : Types I d → Sym I d := fun t => f t.property.choose
  have inj : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    rw [← a.property.choose_spec, ← b.property.choose_spec]
    ext i
    exact (key _ _).trans ((congrArg (fun z : Sym I d => Multiset.count i (↑z : Multiset I)) h).trans
      (key _ _).symm)
  rw [← Sym.card_sym_eq_choose (α:=I),← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective g inj

lemma type_bits (I : Type) [Fintype I] [Nonempty I] :
    bits (Types I (Nat.card I)) ≤ 2 * (Nat.card I : ℝ) := by
  let d := Nat.card I
  let := Fintype.ofFinite (Types I d)
  have : Nonempty (Types I d) := ⟨⟨_,fun _ => Classical.arbitrary I,rfl⟩⟩
  change bits (Types I d) ≤ 2 * (d : ℝ)
  rw [show 2 * (d : ℝ) = ((2*d : ℕ) : ℝ) by push_cast; rfl,
    bits_le_iff,Real.rpow_natCast,← Nat.card_eq_fintype_card]
  have h : Nat.card (Types I d) ≤ 2^(2*d) := calc
    _ ≤ (Fintype.card I+d-1).choose d := type_count I d
    _ ≤ 2^(Fintype.card I+d-1) := Nat.choose_le_two_pow _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [d]; rw [Nat.card_eq_fintype_card]; omega)
  exact_mod_cast h

/- A shared bit at the origin can be sent to the tip at unit cost. -/

end FixedLength
