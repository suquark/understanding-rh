module
public import RH.Supplement.Residues.Extension.LiftClip

/-! Protect a fixed set of global entries, not the later auxiliary tests
used in certifying a solution. The answer covers arbitrary later queries. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

variable {p : ℕ} [Fact p.Prime]
variable (l : List RawCode) (t : Request p) (e : Amount) (x : Reading → Amount)

def capped (l : List RawCode) (x : Reading → Amount) (v : Lift p → Amount) : Prop :=
  ∀ b, b.code ∈ l → (v b).val ≤ (x (.inl b.code)).val

theorem unchanged_on {l : List RawCode} {x : Reading → Amount} {v : Lift p → Amount}
    (ok : capped l x v) (i : Reading) (hi : Issue.raw i ∈ l) :
    read (raise v x) i = read x i := by
  cases i with
  | inr j => rfl
  | inl c =>
    change c ∈ l at hi
    rw [read,raise,reduce]
    cases h : Lift.get p c with
    | none => rfl
    | some b =>
      have q := (Lift.get_ok _ _).mp h
      rw [q] at hi ⊢
      exact (Amount.val_larger ..).trans (max_eq_left (ok b hi))

def binding (l : List RawCode) (t : Request p) (e : Amount)
    (x : Reading → Amount) (v : Lift p → Amount) : Prop :=
  uniform v ∧ capped (support l t) x v ∧
    t.holds e.val (Sum.elim (read x) (read v))

theorem given (he : 0 < e.val) (hx : nonnegative x)
    (ok : ¬ (obstruction l t e).holds 0 (read x)) :
    binding l t e x (offer l t e x) :=
  ⟨uniform_offer l t e x, assigned _ _ _ _ he hx ok⟩

structure Complete (x : Reading → Amount) (v : Lift p → Amount)
    (H : Reading → Amount) : Prop where
  same : uniform v
  lift_names : ∀ {c d : RawCode}, c.equal d = true → reduce v c = reduce v d
  at_zero : ∀ c : RawCode, (∀ i, c.coeff i = (c.coeff i).num) → (reduce v c = none ↔ modEntries p c = 0)
  keep : ∀ i, Issue.raw i ∈ l → read H i = read x i
  cap : ∀ b, (v b).val ≤ read H (.inl b.code)
  laws : t.holds e.val (Sum.elim (read H) (read v))

def allowed (n : ℕ) := exclude (obstruction l t e) (prefixAt n)

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod p} {Ω : Type*} {G : Filter Ω}
    (w : ℚ ≃+* K) (D : Paired Z j ρ G)

theorem enough (he : 0 < e.val) (ht : Admitted t w D) :
    ∀ᶠ n in atTop, allowed l t e n = true :=
  admits_tol _ w D _ (tiny_pos _ he) (admitted ht _)

include w in
theorem certified (he : 0 < e.val) {n : ℕ} {g : GroundInput} {z : List Amount}
    (yes : allowed l t e n = true) (ok : Certificate.check (g.grow n) z = true) :
    let xx := Claim.entry (g.grow n) z
    binding l t e xx (offer l t e xx) := by
  have no := (exclude_iff w _ _).mp yes _ (trim w _ _ (Certificate.confirmed w ok))
  rw [holdsAt,Test.rename_ok] at no
  exact given _ _ _ _ he (positive _ _) (by rw [Claim.read_entry w]; exact no)

end ExactPrice.Residue.Room
end
