-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Requests.TargetBounds
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! A finite family of caps is compatible if a row below them is still
available after any finite geometric request. Minimize the sum of the
integer grid indices before requesting the exclusions for all targets. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice Certified.Watch
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet.Coupling

section
variable {X : Type*} {F : Filter (X → ℝ)} {L M : Finset (X × ℝ)} {T : X} {u : ℝ}

def Holds (L : Finset (X × ℝ)) (p : X → ℝ) := ∀ z ∈ L, p z.1 ≤ z.2

def Compatible (F : Filter (X → ℝ)) (L : Finset (X × ℝ)) :=
  ∃ᶠ p in F, Holds L p

def grid (A : Finset X) (h : ℝ) (m : X → ℕ) :=
  A.image fun x => (x, (m x : ℝ) * h)

lemma grid_iff {A : Finset X} {h : ℝ} {m : X → ℕ} {p : X → ℝ} :
    Holds (grid A h m) p ↔ ∀ x ∈ A, p x ≤ (m x:ℝ) * h := by
  simp [Holds,grid]

def Minimum (F : Filter (X → ℝ)) (A : Finset X) (h : ℝ) (m : X → ℕ) :=
  Compatible F (grid A h m) ∧
    ∀ n : X → ℕ, Compatible F (grid A h n) → ∑ x ∈ A, m x ≤ ∑ x ∈ A, n x

theorem minimum_exists [F.NeBot] (bound : ∀ x, ∃ b : ℝ, ∀ᶠ p in F, p x ≤ b)
    (A : Finset X) {h : ℝ} (step : 0 < h) : ∃ m, Minimum F A h m := by
  choose b hb using bound
  choose n hn using fun x => exists_nat_gt (b x / h)
  have first : Compatible F (grid A h n) := by
    apply Eventually.frequently
    filter_upwards [(eventually_all_finset A).mpr fun x _ => hb x] with p hp
    exact grid_iff.mpr fun x hx => (hp x hx).trans ((div_lt_iff₀ step).mp (hn x)).le
  let possible (k : ℕ) := ∃ m, Compatible F (grid A h m) ∧ ∑ x ∈ A, m x = k
  have ex : ∃ k, possible k := ⟨_,n,first,rfl⟩
  obtain ⟨m,ok,e⟩ := Nat.find_spec ex
  exact ⟨m,ok,fun a ha => e.le.trans (Nat.find_min' ex ⟨a,ha,rfl⟩)⟩

variable {A : Finset X} {h : ℝ} {m : X → ℕ}

/-- Keep every bound in the list while adding the next lower bound at T.
At index zero the added bound is negative. -/
theorem Minimum.reject (min : Minimum F A h m) (step : 0 < h)
    (pos : ∀ᶠ p in F, ∀ x, 0 ≤ p x) (hit : T ∈ A) :
    ¬ Compatible F (insert (T,(m T:ℝ)*h-h) (grid A h m)) := by
  intro attempt
  have atT (p) (ok : Holds (insert (T,(m T:ℝ)*h-h) (grid A h m)) p) :
      p T ≤ (m T:ℝ)*h-h := ok _ (Finset.mem_insert_self ..)
  by_cases zero : m T = 0
  · obtain ⟨p,ok,nn⟩ := (Frequently.and_eventually attempt pos).exists
    have le := atT p ok
    rw [zero,Nat.cast_zero,zero_mul] at le
    linarith only [le,step,nn T]
  let n (x : X) := if x = T then m x - 1 else m x
  have less : ∑ x ∈ A, n x < ∑ x ∈ A, m x :=
    Finset.sum_lt_sum (fun x _ => by unfold n; split <;> omega) ⟨T,hit,by simp [n]; omega⟩
  apply less.not_ge
  refine min.2 n (Frequently.mono attempt fun p ok => grid_iff.mpr fun x hx => ?_)
  by_cases same : x = T
  · subst x
    simpa [n,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr zero),sub_mul] using atT p ok
  · simpa [n,same] using ok (x,(m x:ℝ)*h)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))

end

variable {K : Type} [Field K] (B : Kit K)

lemma power (B : Kit K) (m : ℕ) {x : Obj K Plane} (n : x ≠ 0) :
    ∀ᶠ p in basic B, p (x^m) = (m:ℝ) * p x := by
  refine ⟨∅,fun d _ r => ?_⟩
  simp only [Set.mem_ofPred_eq,Function.comp_apply,map_pow]
  exact r.power ((Obj.map_eq_zero d.index _).not.mpr n) m

/-- Each property requests finitely many targets. On enlarging this set
all caps may change. The intersection uses the same minimizer and row. -/
def paper : Filter (Obj K Plane → ℝ) where
  sets := {P | ∃ A : Finset (Obj K Plane), (∀ x ∈ A, x ≠ 0) ∧
    ∀ D m, A ⊆ D → (∀ x ∈ D, x ≠ 0) → Minimum (basic B) D 1 m →
    ∀ᶠ p in basic B, Holds (grid D 1 m) p → p ∈ P}
  univ_sets := ⟨∅,by simp,fun _ _ _ _ _ => Eventually.of_forall fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨A,nz,h⟩ sub
    exact ⟨A,nz,fun D m inc n r => (h D m inc n r).mono fun _ hp ok => sub (hp ok)⟩
  inter_sets := by
    rintro _ _ ⟨A,nz,h⟩ ⟨C,live,k⟩
    refine ⟨A ∪ C,fun x hx => (Finset.mem_union.mp hx).elim (nz x) (live x),?_⟩
    intro D m inc n r
    filter_upwards [h D m (Finset.subset_union_left.trans inc) n r,
      k D m (Finset.subset_union_right.trans inc) n r] with p u v
    exact fun ok => ⟨u ok,v ok⟩

theorem paper_live (seed : B.Seed) : (paper B).NeBot := by
  rw [Filter.neBot_iff,Ne,← Filter.empty_mem_iff_bot]
  rintro ⟨A,nz,bad⟩
  have := live B seed
  obtain ⟨m,min⟩ := minimum_exists (fun x => ⟨_,bounded B x⟩) A zero_lt_one
  obtain ⟨p,ok,cut⟩ := (Frequently.and_eventually min.1
    (bad A m (Finset.Subset.refl _) nz min)).exists
  exact cut ok

theorem paper_at {T : Obj K Plane} (nz : T ≠ 0) {P : (Obj K Plane → ℝ) → Prop}
    (h : ∀ (L : Finset (Obj K Plane × ℝ)) (j : ℕ),
      (∀ z ∈ L, z.1 ≠ 0 ∧ ∃ n : ℕ, z.2 = (n:ℝ)) → Compatible (basic B) L →
      ¬ Compatible (basic B) (insert (T,(j:ℝ)-1) L) →
      ∀ᶠ p in basic B, Holds L p → p T < (j:ℝ)+1 → P p) :
    ∀ᶠ p in paper B, P p := by
  refine ⟨{T},by simpa using nz,?_⟩
  intro D m inc n min
  have hit : T ∈ D := inc (Finset.mem_singleton_self _)
  have valid : ∀ z ∈ grid D 1 m, z.1 ≠ 0 ∧ ∃ k : ℕ, z.2 = (k:ℝ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨n x hx,m x,mul_one _⟩
  have bad := min.reject zero_lt_one (positive B) hit
  rw [mul_one] at bad
  filter_upwards [h _ _ valid min.1 bad] with p good ok
  exact good ok (lt_add_of_le_of_pos (by simpa using grid_iff.mp ok T hit) zero_lt_one)

theorem paper_raw (S : Finset Plane) (P : (Obj K Plane → ℝ) → Prop)
    (h : ∀ {T : Obj K Plane} (d : Sites T), S ⊆ d.P →
      ∀ r : Replies B d.X, ∀ᶠ w in atTop, P (r.price w ∘ Obj.map d.index)) :
    ∀ᶠ p in paper B, P p :=
  ⟨∅,by simp,fun _ _ _ _ _ => (show ∀ᶠ p in basic B, P p from ⟨S,h⟩).mono fun _ v _ => v⟩

end Certified.Kit.LocalSheet.Coupling
end
