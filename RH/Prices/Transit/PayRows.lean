module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Layer.StockExtend
public import RH.Prices.Fit.FitFace

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
variable {K S : Type} [Field K]

def pay (p : Price K S) (V : Menu K S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : V => p x)

variable {p : Price K S} {V : Menu K S} {x : Obj K S}

lemma pay_le_iff {a : ℝ} : pay p V ≤ a ↔ ∀ x ∈ V, p x ≤ a := by
  simp [pay]

lemma le_pay (p : Price K S) (h : x ∈ V) : p x ≤ pay p V :=
  pay_le_iff.mp le_rfl _ h

lemma pay_max (p : Price K S) (V : Menu K S) : ∃ x ∈ V, pay p V = p x := by
  obtain ⟨⟨x,hx⟩,h⟩ := Finite.exists_max (fun i : V => p i)
  exact ⟨x,hx,le_antisymm (pay_le_iff.mpr fun _ v => h ⟨_,v⟩) (le_pay p hx)⟩

lemma pay_ne_max (A : Rows K S) (V : Menu K S) :
    ∀ᶠ p in A.rows, ∃ x ∈ V, x ≠ 0 ∧ pay p V = p x := by
  obtain ⟨y,hy,zy⟩ := V.live
  filter_upwards [A.laws.zero,A.laws.nonneg y] with p z b
  obtain ⟨x,hx,h⟩ := pay_max p V
  by_cases e : x = 0
  · rw [e] at h
    exact ⟨y,hy,zy,le_antisymm (h.trans_le (z.trans_le b)) (le_pay p hy)⟩
  exact ⟨x,hx,e,h⟩

lemma pay_single (p : Price K S) (hx : x ≠ 0) : pay p (Menu.single x hx) = p x :=
  let ⟨_,h,e⟩ := pay_max p (Menu.single x hx)
  e.trans (congrArg p h)

lemma pay_mul (A : Rows K S) (U V : Menu K S) :
    ∀ᶠ p in A.rows, pay p (U*V) = pay p U + pay p V := by
  have mul (a b : Obj K S) : ∀ᶠ p in A.rows, a ≠ 0 → b ≠ 0 → p (a*b) = p a + p b := by
    by_cases h : a ≠ 0 ∧ b ≠ 0
    · exact (A.laws.mul h.1 h.2).mono fun _ v _ _ => v
    exact Eventually.of_forall fun _ l r => (h ⟨l,r⟩).elim
  filter_upwards [pay_ne_max A U,pay_ne_max A V,pay_ne_max A (U*V),
    (eventually_all_finite U.finite).mpr fun a _ =>
      (eventually_all_finite V.finite).mpr fun b _ => mul a b] with p a b c all
  obtain ⟨x,hx,nx,ex⟩ := a
  obtain ⟨y,hy,ny,ey⟩ := b
  obtain ⟨_,⟨l,hl,r,hr,rfl⟩,ne,e⟩ := c
  refine le_antisymm ?_ ?_
  · have h := left_ne_zero_of_mul ne
    have k := right_ne_zero_of_mul ne
    rw [e,all l hl r hr h k]
    exact add_le_add (le_pay _ hl) (le_pay _ hr)
  rw [ex,ey,← all x hx y hy nx ny]
  exact le_pay _ (Menu.mul_mem hx hy)

end FiniteStock
