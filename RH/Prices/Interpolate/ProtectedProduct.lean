module
public import RH.Prices.Interpolate.OneMark
public import RH.Prices.Interpolate.RationalCells

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace InsertRows
variable {K S T : Type} [Field K] {F : Filter (Obj K S → ℝ)}

theorem smaller (law : Sheet F id) {G : Filter (Obj K S → ℝ)} (sub : G ≤ F) :
    Sheet G id where
  zero := law.zero.filter_mono sub
  nonneg x := (law.nonneg x).filter_mono sub
  mul a b := (law.mul a b).filter_mono sub
  tx h c := (law.tx h c).filter_mono sub

private theorem prodValue (law : Sheet F id) {I : Type*} (s : Finset I)
    (a : I → Obj K S) (nz : ∀ x ∈ s, a x ≠ 0) :
    ∀ᶠ p in F, p (∏ x ∈ s, a x) = ∑ x ∈ s, p (a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using law.one
  | insert x s hx ih =>
    have k (y) (m : y ∈ s) := nz y (Finset.mem_insert_of_mem m)
    filter_upwards [ih k,law.mul (nz x (Finset.mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr k)] with p h e
    rw [Finset.prod_insert hx,Finset.sum_insert hx,← h]
    exact e

variable [Finite T] (i : S → T) (f : Bool → T → S) (t : Bool → ℚ)
  (left : ∀ j, Function.LeftInverse (f j) i) (nn : ∀ j, 0 ≤ t j) (one : ∑ j, t j = 1)
include left nn one

/-- The lower bound for the product becomes a lower bound for the sum.
All upper bounds use rational coefficients and the same two projections. -/
theorem protect [F.NeBot] (law : Sheet F id) (u : Obj K S → ℚ) (nu : ∀ a, 0 ≤ u a)
    (upper : ∀ a, ∀ᶠ p in F, p a ≤ (u a:ℝ))
    (s : Finset (Obj K S)) (nz : ∀ x ∈ s, x ≠ 0)
    {L : ℝ} (lower : ∀ᶠ p in F, L ≤ ∑ x ∈ s, p x) :
    ∃ G : Filter (Obj K T → ℝ), G.NeBot ∧ Sheet G id ∧
      (∀ x, ∀ᶠ q in G, q x ≤ (rate f t u x:ℝ)) ∧
      ∀ᶠ q in G, ∀ x ∈ s,
        q (Obj.map i x) ≤ (u x:ℝ) ∧
        (u x:ℝ) - q (Obj.map i x) ≤ (∑ y ∈ s, (u y:ℝ)) - L := by
  let z := ∏ x ∈ s, x
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
  have price : ∀ᶠ p in F, L ≤ p z := by
    filter_upwards [lower,prodValue law s id nz] with p lo eq
    exact lo.trans_eq eq.symm
  let r := issue i f t u hz L
  obtain ⟨G,live,valid,_,hi,lo⟩ :=
    Unfixed.prices r (works i f t u hz L law left nn one nu upper price)
  have bound : ∀ x, ∀ᶠ q in G, q x ≤ (rate f t u x:ℝ) := by
    intro x
    by_cases e : x = 0
    · have a : 0 ≤ rate f t u x := Finset.sum_nonneg fun j _ => mul_nonneg (nn j) (nu _)
      subst x
      exact valid.zero.mono fun _ h => h.trans_le (by exact_mod_cast a)
    have h := hi x e
    change ∀ᶠ q in G, q x ≤ (fee f t u (single x e):ℝ) at h
    rwa [fee_atom] at h
  refine ⟨G,live,valid,bound,?_⟩
  have up (x) : ∀ᶠ q in G, q (Obj.map i x) ≤ (u x:ℝ) := by
    have k : rate f t u (Obj.map i x) = u x := by
      unfold rate
      simp_rw [Obj.leftInverse_map (left _) x]
      rw [← Finset.sum_mul,one,one_mul]
    exact k ▸ bound (Obj.map i x)
  have low : ∀ᶠ q in G, L ≤ q (Obj.map i z) := by
    have a : Obj.map i z ≠ 0 := by simpa using hz
    exact lo _ a (by change single _ a = Menu.map i (single z hz);rw [Menu.map_single])
  have transferred : ∀ᶠ q in G, L ≤ ∑ x ∈ s, q (Obj.map i x) := by
    filter_upwards [low,prodValue valid s (Obj.map i) (by simpa using nz)] with q a b
    unfold z at a
    rwa [map_prod,b] at a
  filter_upwards [transferred,(eventually_all_finset s).mpr (fun x _ => up x)] with q a b
  intro x hx
  refine ⟨b x hx,?_⟩
  have le := Finset.single_le_sum (f:=fun y => (u y:ℝ) - q (Obj.map i y))
    (fun y hy => sub_nonneg.mpr (b y hy)) hx
  rw [Finset.sum_sub_distrib] at le
  exact le.trans (sub_le_sub_left a _)

end InsertRows
