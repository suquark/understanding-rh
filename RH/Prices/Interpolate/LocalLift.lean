module
public import RH.Prices.Interpolate.ProtectedProduct

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace InsertRows

variable {K S T : Type} [Field K] [Finite T] {F : Filter (Obj K S → ℝ)} [F.NeBot]
  (i : S → T) (f : Bool → T → S) (t : Bool → ℚ)
  (left : ∀ j, Function.LeftInverse (f j) i) (nn : ∀ j, 0 ≤ t j) (one : ∑ j, t j = 1)

def bound (p : Obj K S → ℝ) (x : Obj K T) : ℝ :=
  ∑ j, (t j:ℝ) * p (Obj.map (f j) x)

include left nn one
/-- The old row may be chosen after the finite list of new comparisons.
Any further old test in F and any further new test in G can be imposed. -/
theorem near (law : Sheet F id) (cap : ∀ x, ∃ b : ℝ, ∀ᶠ p in F, p x ≤ b)
    (s : Finset (Obj K S)) (v : Finset (Obj K T)) {ε : ℝ} (pos : 0 < ε) :
    ∃ (H : Filter (Obj K S → ℝ)) (G : Filter (Obj K T → ℝ)),
      H.NeBot ∧ H ≤ F ∧ G.NeBot ∧ Sheet G id ∧
      ∀ᶠ p in H, ∀ᶠ q in G,
        (∀ x ∈ s, |q (Obj.map i x) - p x| ≤ ε) ∧
        ∀ y ∈ v, q y ≤ bound f t p y + ε := by
  let A := s.erase 0
  let B := s ∪ (v.image (Obj.map (f true)) ∪ v.image (Obj.map (f false)))
  let δ := ε / ((A.card:ℝ) + 1)
  have pd : 0 < δ := by unfold δ; positivity
  have small : (A.card:ℝ) * δ + δ = ε := by
    rw [← add_one_mul]
    exact mul_div_cancel₀ _ (by positivity)
  have de : δ ≤ ε := by linarith only [small,mul_nonneg (Nat.cast_nonneg A.card) pd.le]
  obtain ⟨H,u,live,sub,nu,major,cell⟩ := localize (F:=F) law.nonneg cap B pd
  have old := smaller law sub
  let L := (∑ x ∈ A, (u x:ℝ)) - (A.card:ℝ)*δ
  have lower : ∀ᶠ p in H, L ≤ ∑ x ∈ A, p x := by
    filter_upwards [cell] with p a
    apply sub_le_iff_le_add.mpr
    have k := Finset.sum_le_sum (s:=A) fun x hx =>
      a x (Finset.mem_union_left _ (Finset.mem_of_mem_erase hx))
    rwa [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at k
  obtain ⟨G,gl,valid,upper,held⟩ := protect i f t left nn one old u nu major A
    (fun _ hx => (Finset.mem_erase.mp hx).1) lower
  refine ⟨H,G,live,sub,gl,valid,?_⟩
  filter_upwards [cell,old.zero,(eventually_all_finset s).mpr fun x _ => major x] with p h z hi
  filter_upwards [held,valid.zero,(eventually_all_finset v).mpr fun y _ => upper y] with q r z' top
  constructor
  · intro x hx
    by_cases ne : x = 0
    · subst x
      change p 0 = 0 at z
      change q 0 = 0 at z'
      simpa [z,z'] using pos.le
    obtain ⟨a,b⟩ := r x (Finset.mem_erase.mpr ⟨ne,hx⟩)
    unfold L at b
    rw [abs_le]
    constructor
    · linarith only [b,small,pd,hi x hx]
    · linarith only [a,h x (Finset.mem_union_left _ hx),de]
  intro y hy
  apply (top y hy).trans
  have inc (j : Bool) : Obj.map (f j) y ∈ B := by
    apply Finset.mem_union_right
    cases j
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
  rw [rate,bound,Rat.cast_sum]
  have s1 : ∑ j, (t j:ℝ) = 1 := by exact_mod_cast one
  calc
    _ ≤ ∑ j, (t j:ℝ) * (p (Obj.map (f j) y) + ε) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left ((h _ (inc j)).trans (add_le_add_right de _))
        (by exact_mod_cast nn j)
    _ = _ := by simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,s1,one_mul]

end InsertRows
