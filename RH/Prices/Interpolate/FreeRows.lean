module
public import RH.Prices.Purchases.BuyReject
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Use one common binary label as the unit. Each finite batch can
choose its own prices, subject to all comparisons in that batch. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter ShortFit
open scoped Classical Pointwise
noncomputable section

namespace Unfixed
open Menu
variable {K S : Type} [Field K]

/-- The two bounds on a single entry can be imposed on any finite
list by the existing finite elimination, without pinning a limit. -/
theorem prices (r : ShortFit.Book K S) (ok : r.Works) :
    ∃ F : Filter (Obj K S → ℝ), F.NeBot ∧ Sheet F id ∧ Settled F id ∧
      (∀ x, ∀ h : x ≠ 0, ∀ᶠ p in F, p x ≤ r.fee (single x h)) ∧
      (∀ x, ∀ h : x ≠ 0, r.mark (single x h) →
        ∀ᶠ p in F, r.minimum (single x h) ≤ p x) := by
  have : r.draft.NeBot := r.live ok
  have live : NeBot (closeRows r.draft id) := by
    rw [← map_neBot_iff Prod.fst,projection_eq]
    infer_instance
  let F := Filter.map Prod.snd (closeRows r.draft id)
  have exactRules : Settled F id :=
    fun c hc => eventually_map.mpr (settled r.draft id c (fun d e => eventually_map.mp (hc d e)))
  refine ⟨F,(map_neBot_iff _).2 live,(r.valid le_rfl).mapped,exactRules,?_,?_⟩
  · intro x h
    apply exactRules.le (f:=.var x) (g:=.fixed (r.fee (single x h)))
    intro d hd
    apply eventually_map.mpr
    filter_upwards [over.eventually (r.upper h (half_pos hd)),close (half_pos hd)] with z hi b
    change z.2 x ≤ r.fee (single x h) + d
    have ne : |z.2 x - z.1 x| ≤ d/2 := b x
    linarith only [hi,(abs_le.mp ne).2]
  · intro x h marked
    apply exactRules.le (f:=.fixed (r.minimum (single x h))) (g:=.var x)
    intro d hd
    apply eventually_map.mpr
    filter_upwards [over.eventually (r.lower h marked (half_pos hd)),close (half_pos hd)] with z lo b
    change r.minimum (single x h) ≤ z.2 x + d
    have ne : |z.2 x - z.1 x| ≤ d/2 := b x
    linarith only [lo,(abs_le.mp ne).1]

open ShortFit.Batch TensorHeight Tropical
variable [Fintype S] [Nonempty S] {x : Obj K S}

/-- The target and every alternative can be compared on the same
row, with an additive margin equal to the price of the common bit. -/
theorem rows (hx : x ≠ 0) (V : Menu K S) (m : ℕ) (bad : ¬ Bought V m x) :
    ∃ F : Filter (Obj K S → ℝ), F.NeBot ∧ Sheet F id ∧ Settled F id ∧
    ∀ᶠ p in F, 0 < p (coin K S) ∧
      ∀ y ∈ V, y ≠ 0 → (m:ℝ) * p y + p (coin K S) ≤ p x := by
  let c := coin K S
  let X := single x hx
  let W := repeatRows V m
  let Y := W * single c coin_ne
  have miss : ¬ ∃ k : ℕ, Cert (X^(k+1)) (Y^k) := by
    rintro ⟨k,r⟩
    have sub : (W : Set (Obj K S)) ⊆ (V : Set (Obj K S))^m := by
      rintro _ ⟨y,hy,rfl⟩
      exact Set.pow_mem_pow hy
    apply bad
    refine ⟨k,?_⟩
    rw [pow_mul (V : Set (Obj K S))]
    exact (Menu.sale hx W r).mono
      (Set.mul_subset_mul (Set.pow_subset_pow_left sub) Set.Subset.rfl)
  obtain ⟨r,work,mark,unit,bound⟩ := marked X Y bitBound (caps W) miss
  obtain ⟨F,live,law,closed,up,lo⟩ := prices r work
  refine ⟨F,live,law,closed,?_⟩
  have high : ∀ᶠ p in F, 1 ≤ p x := by
    have h := lo x hx mark
    rw [show r.minimum (single x hx) = 1 from unit] at h
    exact h
  have one : ∀ᶠ p in F, 0 < p c := by
    filter_upwards [high,law.res (coin_fits x),law.pow c (coinBits x)] with p h b e
    by_contra! le
    have a : p x ≤ (coinBits x:ℝ)*p c := b.trans_eq e
    exact (by norm_num : ¬(1:ℝ) ≤ 0)
      (h.trans (a.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) le)))
  apply one.and
  apply (eventually_all_finite V.finite).mpr
  intro y mem
  by_cases hy : y = 0
  · exact Eventually.of_forall fun _ h => (h hy).elim
  have yn : y^m*c ≠ 0 := mul_ne_zero (pow_ne_zero m hy) coin_ne
  have cap : r.fee (single _ yn) ≤ 1 :=
    bound _ (le_iff.mpr (Set.singleton_subset_iff.mpr ⟨_,⟨y,mem,rfl⟩,_,rfl,rfl⟩))
  filter_upwards [high,up _ yn,law.pow y m,law.mul (pow_ne_zero m hy) (show c ≠ 0 from coin_ne)]
    with p h b pow mul
  intro _
  change p (y^m*c) = p (y^m) + p c at mul
  change p (y^m) = (m:ℝ) * p y at pow
  rw [mul,pow] at b
  exact b.trans (cap.trans h)

end Unfixed
