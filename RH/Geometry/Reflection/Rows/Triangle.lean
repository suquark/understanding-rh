import RH.Geometry.Reflection.Rows.Widths
import RH.Tensor.Wires.Triangle

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
variable {K S : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open Real Topology
variable {F : Filter (Obj K S → ℝ)}
variable (law : Sheet F id) (cap : Bounded F) (st : Settled F id)
include law cap st

lemma triangle_cost (f : Fin 3 → S) (A : Finset S) (hf : Set.range f = A) :
    ∀ᶠ p in F, 2 * width p A ≤ distTable p (f 0) (f 1) + distTable p (f 1) (f 2)
      + distTable p (f 2) (f 0) := by
  let e (i j : Fin 3) := (Raw.edge K (f i) (f j) (Fin 2)).obj
  obtain ⟨w,c⟩ := cap (textBit K A)
  refine (st.le (f:=.mul 2 (.var (textBit K A)))
    (g:=plus (plus (.var (e 0 1)) (.var (e 1 2))) (.var (e 2 0))) ?_).mono (fun p h =>
      by simpa [plus,e,width,textBit,distTable] using h)
  intro ε he
  obtain ⟨n,b⟩ := exists_nat_gt (max 3 (5*w/ε))
  have hn : 3 ≤ n := by exact_mod_cast ((le_max_left _ _).trans b.le)
  have hw : 5*w < n*ε := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt b)
  filter_upwards [TriangleLayer.cost (G:=F) (fun r => law.res r) (fun a b => law.mul a b)
    (fun {x} _ i => law.pow x i) f (Fin 2) hn,label law f A hf,c] with p cost eq c
  rw [eq] at cost
  change width p A ≤ w at c
  simp [plus]
  change 2*width p A ≤ p (e 0 1) + p (e 1 2) + p (e 2 0) + ε
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
  unfold e
  linarith only [cost,c,hw,he]

lemma three [DecidableEq S] (x y z : S) :
    ∀ᶠ p in F, width p {x,y,z} ≤ (distTable p x y + distTable p y z + distTable p z x)/2 := by
  let f : Fin 3 → S := ![x,y,z]
  have hf : Set.range f = (↑({x,y,z} : Finset S) : Set S) := by
    ext i
    simp only [Set.mem_range,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  filter_upwards [triangle_cost law cap st f _ hf] with p h
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact h

end FiniteReflection
