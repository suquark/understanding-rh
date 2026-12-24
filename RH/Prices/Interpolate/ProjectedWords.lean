module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Interpolate.FreeRows

@[expose] public section
/-! Give every projected letter a rational upper bound. Multiplication
concatenates the lists of letters. A union pads the shorter list. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open ShortFit Filter Receipts
open scoped Classical Pointwise
noncomputable section
namespace InsertRows
variable {K S T : Type} [Field K]
variable (f : Bool → T → S) (t : Bool → ℚ)

/-- A common supply of tickets for all the generators in one finite request. -/
def pay (V : Set (Ticket K S)) (X : Menu K T) (b : ℝ) :=
  ∃ (Y : Menu K T) (k : ℕ) (q : ℚ), Cert X Y ∧ 0 ≤ q ∧ (q:ℝ) ≤ b ∧
    ∀ y ∈ Y, ∃ w : Bool → Ticket K S, (∀ j, w j ∈ V^k ∧
      (w j).1 = Obj.map (f j) y) ∧ ∑ j, t j * cost (w j) ≤ q

theorem budget {V : Set (Ticket K S)} (e : 1 ∈ V) :
    Tropical.Budget Cert (pay f t V) where
  one := by
    refine ⟨1,0,0,Cert.laws.refl _,le_rfl,by simp,fun _ h => ⟨fun _ => 1,?_,?_⟩⟩
    · simp [Menu.mem_one.mp h]
    simp [cost_one]
  mono := by
    rintro _ _ _ h ⟨Y,k,q,a,b,c,d⟩
    exact ⟨Y,k,q,Cert.comp h a,b,c,d⟩
  mul := by
    rintro _ _ _ _ ⟨Y,k,q,u,h,a,s⟩ ⟨Z,l,r,v,g,b,m⟩
    refine ⟨Y*Z,k+l,q+r,Cert.laws.mul u v,add_nonneg h g,?_,?_⟩
    · rw [Rat.cast_add]; exact add_le_add a b
    rintro _ ⟨y,hy,z,hz,rfl⟩
    obtain ⟨A,ha,ea⟩ := s y hy
    obtain ⟨B,hb,eb⟩ := m z hz
    refine ⟨fun j => A j * B j,fun j => ?_,?_⟩
    · rw [pow_add,Prod.fst_mul,map_mul,(ha j).2,(hb j).2]
      exact ⟨Set.mul_mem_mul (ha j).1 (hb j).1,rfl⟩
    simp_rw [cost_mul,mul_add,Finset.sum_add_distrib]
    exact add_le_add ea eb
  sup := by
    rintro _ _ _ _ ⟨Y,k,q,u,h,a,s⟩ ⟨Z,l,r,v,_,b,m⟩
    refine ⟨Y⊔Z,max k l,max q r,Cert.laws.sup u v,le_max_of_le_left h,?_,?_⟩
    · rw [Rat.cast_max]; exact max_le_max a b
    intro y hy
    rcases hy with hy|hy
    · obtain ⟨A,ha,ea⟩ := s y hy
      exact ⟨A,fun j => ⟨Set.pow_subset_pow_right e (le_max_left ..) (ha j).1,(ha j).2⟩,
        ea.trans (le_max_left ..)⟩
    obtain ⟨A,ha,ea⟩ := m y hy
    exact ⟨A,fun j => ⟨Set.pow_subset_pow_right e (le_max_right ..) (ha j).1,(ha j).2⟩,
      ea.trans (le_max_right ..)⟩

variable (u : Obj K S → ℚ)

def rate (x : Obj K T) : ℚ := ∑ j, t j * u (Obj.map (f j) x)

def fee (X : Menu K T) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : X => rate f t u x)

theorem fee_atom {x : Obj K T} (h : x ≠ 0) : fee f t u (single x h) = rate f t u x := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro z _
    exact (congrArg (rate f t u) (show z.val = x from z.property)).le
  exact Finset.le_sup' (fun z : single x h => rate f t u z)
    (Finset.mem_univ (⟨x,rfl⟩ : single x h))

theorem fee_pos (ht : ∀ j, 0 ≤ t j) (hu : ∀ x, 0 ≤ u x) (X : Menu K T) :
    0 ≤ fee f t u X := by
  let x : X := Classical.ofNonempty
  have h : 0 ≤ rate f t u x := Finset.sum_nonneg fun j _ => mul_nonneg (ht j) (hu _)
  exact h.trans (Finset.le_sup' (fun z : X => rate f t u z) (Finset.mem_univ x))

def ticket (x : Obj K S) : Ticket K S := (x,Multiplicative.ofAdd (u x))

theorem given {V : Set (Ticket K S)} {X : Menu K T}
    (ht : ∀ j, 0 ≤ t j) (hu : ∀ x, 0 ≤ u x)
    (inc : ∀ x ∈ X, ∀ j, ticket u (Obj.map (f j) x) ∈ V) :
    pay f t V X (fee f t u X : ℝ) := by
  refine ⟨X,1,_,Cert.laws.refl _,fee_pos f t u ht hu X,le_rfl,fun y m => ?_⟩
  refine ⟨fun j => ticket u (Obj.map (f j) y),fun j => ?_,?_⟩
  · rw [pow_one]; exact ⟨inc y m j,rfl⟩
  exact Finset.le_sup' (fun x : X => rate f t u x) (Finset.mem_univ (⟨y,m⟩ : X))

end InsertRows
