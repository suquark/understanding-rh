module
public import RH.Prices.Interpolate.ProjectedWords
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Set.Finite.Powerset

/- The finite packet uses only one power. Removing free padding bounds
the relevant words before the old prices are chosen. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open ShortFit Filter Receipts
open scoped Classical Pointwise
namespace InsertRows.FixedPower
variable {K S T : Type} [Field K]

/-- Forget padding. The ticket price controls the number of other factors. -/
lemma shorten {V : Set (Ticket K S)} {δ : ℝ}
    (pos : ∀ a ∈ V, a = 1 ∨ δ ≤ (cost a : ℝ))
    {k : ℕ} {a : Ticket K S} (ha : a ∈ V ^ k) :
    ∃ m : ℕ, a ∈ V ^ m ∧ (m : ℝ) * δ ≤ (cost a : ℝ) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero, Set.mem_one] at ha
    subst a
    exact ⟨0, by simp, by simp [cost_one]⟩
  | succ k ih =>
    rw [pow_succ] at ha
    obtain ⟨x,hx,y,hy,rfl⟩ := ha
    obtain ⟨m,hm,le⟩ := ih hx
    rcases pos y hy with rfl | h
    · simp only [mul_one]
      exact ⟨m,hm,le⟩
    refine ⟨m+1, by rw [pow_succ]; exact Set.mul_mem_mul hm hy, ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, cost_mul, Rat.cast_add]
    exact add_le_add le h

variable {F : Filter (Obj K S → ℝ)} (law : Sheet F id)
include law

private lemma subadd (x y : Obj K S) :
    ∀ᶠ p in F, p (x*y) ≤ p x + p y := by
  by_cases z : x*y = 0
  · filter_upwards [law.zero, law.nonneg x, law.nonneg y] with p h a b
    rw [z]
    exact h.trans_le (add_nonneg a b)
  exact (law.mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)).mono fun _ h => h.le

/-- Only the alphabet and the effective length are fixed. The price labels
and the set of tickets can be chosen after the old row is known. -/
lemma words {A : Set (Obj K S)} (fin : A.Finite) (N : ℕ) :
    ∀ᶠ p in F, ∀ V : Set (Ticket K S),
      (∀ a ∈ V, a.1 ∈ A ∧ p a.1 ≤ (cost a : ℝ)) →
      ∀ a ∈ V ^ N, a.1 ∈ A ^ N ∧ p a.1 ≤ (cost a : ℝ) := by
  induction N with
  | zero =>
    filter_upwards [law.one] with p h
    intro V _ a ha
    rw [pow_zero, Set.mem_one] at ha
    subst a
    exact ⟨by simp, by simpa only [Prod.fst_one, cost_one, Rat.cast_zero, id_eq] using h.le⟩
  | succ N ih =>
    have sums := (eventually_all_finite (Menu.finite_pow fin N)).mpr fun x _ =>
      (eventually_all_finite fin).mpr fun y _ => subadd law x y
    filter_upwards [ih, sums] with p old step
    intro V cap a ha
    rw [pow_succ] at ha
    obtain ⟨x,hx,y,hy,rfl⟩ := ha
    obtain ⟨mx,lx⟩ := old V cap x hx
    obtain ⟨my,ly⟩ := cap y hy
    rw [pow_succ, Prod.fst_mul, cost_mul, Rat.cast_add]
    exact ⟨Set.mul_mem_mul mx my,(step _ mx _ my).trans (add_le_add lx ly)⟩

/-- The left side is fixed. Ask for all *certified* right sides inside U.
This is a filter lemma and does not decide the derivability of a comparison. -/
lemma menus {U : Set (Obj K S)} (fin : U.Finite) {x : Obj K S} (hx : x ≠ 0) :
    ∀ᶠ p in F, ∀ Y : Menu K S, (Y : Set (Obj K S)) ⊆ U →
      Cert (single x hx) Y → ∃ y ∈ Y, p x ≤ p y := by
  have fm : {Y : Menu K S | (Y : Set (Obj K S)) ⊆ U}.Finite :=
    fin.powerset.preimage (SetLike.coe_injective.injOn)
  apply (eventually_all_finite fm).mpr
  intro Y _
  by_cases h : Cert (single x hx) Y
  · exact (law.tx hx h).mono fun _ a _ => a
  exact Eventually.of_forall fun _ z => (h z).elim

variable [Finite T] (i : S → T) (f : Bool → T → S) (t : Bool → ℚ)

/-- Uniform safety for the *one* power used by Units.keep. The old tests
are selected before p, V, b, the supply comparison, and its padded length.
There is no request that a single p work for every exponent. -/
theorem safe
    (left : ∀ j, Function.LeftInverse (f j) i)
    (nn : ∀ j, 0 ≤ t j) (unit : ∑ j, t j = 1)
    {z : Obj K S} (hz : z ≠ 0) (n : ℕ)
    {A : Set (Obj K S)} (fin : A.Finite) (e : 1 ∈ A)
    {B : ℝ} (top : ∀ᶠ p in F, p z ≤ B)
    {D : ℚ} (nd : 0 ≤ D) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ p in F, ∀ V : Set (Ticket K S), V.Finite → 1 ∈ V →
      (∀ a ∈ V, a.1 ∈ A ∧ p a.1 ≤ (cost a : ℝ)) →
      (∀ a ∈ V, 0 ≤ cost a ∧ cost a ≤ D) →
      (∀ a ∈ V, a = 1 ∨ δ ≤ (cost a : ℝ)) →
      ∀ b, pay f t V ((Menu.map i (single z hz))^n) b →
        p z * n ≤ b + D := by
  let N := ⌈(B*n + (D:ℝ))/δ⌉₊
  have enough : B*n + (D:ℝ) ≤ (N:ℝ)*δ := (div_le_iff₀ d).mp (Nat.le_ceil _)
  filter_upwards [top, law.one, law.pow z n, words law fin N,
    menus law (Menu.finite_pow fin N) (pow_ne_zero n hz)] with p h one pow word cmp
  intro V fv ev caps costs mincost b paid
  by_cases over : B*n ≤ b
  · exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)).trans
      (over.trans (le_add_of_nonneg_right (by exact_mod_cast nd)))
  obtain ⟨Y,k,q,tx,nq,le,sup⟩ := paid
  let r : Receipt (I:=Bool) i Y :=
    ⟨f,left,t,nn,unit,V,fv,k,D,q,nd,costs,fun y hy _ => sup y hy⟩
  have cert : Cert (single (z^n) (pow_ne_zero n hz)) r.Z := by
    have a : Cert (Menu.map i ((single z hz)^n)) Y := by rw [map_pow]; exact tx
    apply Cert.comp _ (Cert.reduce r a)
    exact Cert.laws.of_le (Menu.le_iff.mpr (Set.singleton_subset_iff.mpr (Menu.pow_mem rfl n)))
  have cheap : ∀ y ∈ r.Z, y ∈ A ^ N ∧ p y ≤ (q:ℝ) + D := by
    rintro _ (rfl | ⟨a,⟨ha,ca⟩,rfl⟩)
    · exact ⟨Set.one_mem_pow e, one.trans_le (by exact_mod_cast add_nonneg nq nd)⟩
    have c : (cost a:ℝ) ≤ (q:ℝ) + D := by
      change cost a ≤ q + D at ca
      exact_mod_cast ca
    obtain ⟨m,hm,lt⟩ := shorten mincost (show a ∈ V ^ k from ha)
    have sm : (m:ℝ) * δ ≤ (N:ℝ)*δ :=
      lt.trans (c.trans ((add_le_add_left (le.trans (le_of_not_ge over)) _).trans enough))
    have mn : m ≤ N := Nat.cast_le.mp (le_of_mul_le_mul_right sm d)
    obtain ⟨u,w⟩ := word V caps a (Set.pow_subset_pow_right ev mn hm)
    exact ⟨u,w.trans c⟩
  obtain ⟨y,hy,a⟩ := cmp r.Z (fun y m => (cheap y m).1) cert
  rw [mul_comm]
  exact pow.symm.trans_le (a.trans ((cheap y hy).2.trans (add_le_add_left le _)))

end InsertRows.FixedPower
end
