module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Pages.Spec
public import RH.Geometry.Reflection.Twist.TwistSpec
import RH.Prices.Views.Restrictions
import RH.Prices.Rules.Defs
import RH.Prices.Views.Expansion
import RH.Prices.Rules.Basic
import RH.Prices.Rules.Soft

/-!
# Pricing the revealed tensor as the twist

For the tensor in Theorem `t:mirrorbound`, `place_view` identifies
the observations of the central labels and `push_place` recovers
the coefficients of the explicit twisted tensor.
These identities precede the choice of price units.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Raw tensor after the reveal at site `b`. -/
public abbrev rawAfter (q : ℕ) [Fact q.Prime] (n : ℕ) (S K₁ : Finset Plane)
    (b : Plane) : Raw (ZMod q) Plane :=
  Twist.mirrorRaw (ZMod q) (Subtype.val : K₁ → Plane) b S (ZMod q) n

variable {q : ℕ} [Fact q.Prime] {n : ℕ} {S K₁ : Finset Plane}

local notation "word" => Fin n → ZMod q
local notation "perm" => Equiv.Perm (Fin n)

/-- Place the labels into the explicit tensor coordinates. -/
def place (S K₁ : Finset Plane) (p : word × perm) :
    (Option K₁ → word) × (S → perm) :=
  (fun i => i.elim (permuted p) (fun _ => p.1), fun _ => p.2)

lemma place_view (b : Plane) :
    (rawAfter q n S K₁ b).lay.view.comap (place S K₁) =
    baseView q n S K₁ ⊔ View.copy b permuted := by
  ext s p p'
  constructor
  · rintro ⟨hw, hp⟩
    exact ⟨⟨fun h => hw (some ⟨s, h⟩) rfl, fun h => hp ⟨s, h⟩ rfl⟩, hw none⟩
  · rintro ⟨⟨hw, hp⟩, hb⟩
    constructor
    · rintro (_ | i) he
      · exact hb he
      · exact hw (he ▸ i.property)
    · intro i he
      exact hp (he ▸ i.property)

omit [Fact q.Prime] in
lemma place_eq (x : Option K₁ → word) (y : S → perm) (Y : word) (π : perm) :
    place S K₁ (Y, π) = (x, y) ↔
      Y = x none ∘ π ∧ (∀ i, x none ∘ π = x (some i)) ∧ y = (fun _ => π) := by
  constructor
  · intro h
    obtain rfl : (place S K₁ (Y, π)).1 = x := congrArg Prod.fst h
    obtain rfl : (place S K₁ (Y, π)).2 = y := congrArg Prod.snd h
    simp [place, permuted, Function.comp_assoc]
  · rintro ⟨rfl, hi, rfl⟩
    refine Prod.ext (funext ?_) rfl
    rintro (_ | i)
    · simp [place, permuted, Function.comp_assoc]
    exact hi i

/-- Pushforward of coefficients reproduces the sum over permutations exactly:
for fixed permutation, the original word is forced by the permuted one. -/
lemma push_place (b : Plane) :
    View.push (place S K₁) 1 = (rawAfter q n S K₁ b).val := by
  funext ⟨x, y⟩
  rw [View.push_apply, Fintype.sum_prod_type_right]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro π _
  simp only [place_eq, ite_and, Pi.one_apply, tmul_apply]
  rw [Fintype.sum_ite_eq']
  split_ifs <;> simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
