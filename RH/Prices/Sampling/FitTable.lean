module
public import RH.Prices.Fit.FitFace

@[expose] public section

universe u
namespace ShortFit
/-- A finite system of integer constraints. Each triple (i,j,k) is the
equation k=i*j in the supplied multiplication table. A comparison at i
lists the alternatives t in which some entry must cover i up to one. -/
structure Table (I : Type u) where
  lo : I → ℕ
  hi : I → ℕ
  products : I → I → I → Bool
  choices : I → Finset (Finset I)

namespace Table
variable {I : Type u} [Fintype I] (T : Table I)

abbrev Row := (i : I) → Fin (T.hi i + 1)

def fits (a : T.Row) : Prop :=
  (∀ i, T.lo i ≤ (a i).val) ∧
  (∀ i, ∀ t ∈ T.choices i, ∃ j ∈ t, (a i).val ≤ (a j).val + 1) ∧
  (∀ i j k, T.products i j k →
    (a k).val ≤ (a i).val + (a j).val + 2 ∧
    (a i).val + (a j).val ≤ (a k).val + 2)

instance (a : T.Row) : Decidable (T.fits a) := by unfold Table.fits; infer_instance

/-- Enumerate the whole bounded box. The search has ∏ᵢ(hi(i)+1)
candidates and all comparisons are between ordinary naturals. -/
def answers [DecidableEq I] : Finset T.Row :=
  Finset.univ.filter fun a => T.fits a

@[simp] theorem mem [DecidableEq I] {a : T.Row} : a ∈ T.answers ↔ T.fits a :=
  (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))

end Table
end ShortFit
end
