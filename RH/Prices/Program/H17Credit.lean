module
public import RH.Prices.Profiles.CodeCheck
public import RH.Geometry.Sharing.Bounds.PaperTests

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

abbrev Money (K : Type) [Field K] := Obj K Plane → ℝ
abbrev Cost (K : Type) [Field K] := Money K → ℝ
def height (x : Obj K S) (p : Money K) := p (Obj.map (Subtype.val : S → Plane) x) * log 2
def signed (v : FinPlace K) (x : Obj K S) := (topOrder v x : ℝ) * log v.step

variable {v : FinPlace K} {G : Filter (Money K)} {A B : Type} [Finite A] [Finite B]
    {r s : Cost K} {x y : Obj K S}

def above (v : FinPlace K) (q : ℤ) (T U : A → K) :=
  ∀ i, v.reading (T i - U i) ≤ WithZero.exp (q-1)

def clears (v : FinPlace K) (L : Layout S A) (T : A → K)
    (G : Filter (Money K)) (r : Cost K) :=
  ∃ C : Finset (A → K), ∀ᶠ p in G, ∀ q : ℤ, ∃ U ∈ C, above v q T U ∧
    (U ≠ 0 → height (Raw.of L U).obj p + q * log v.step ≤ r p)

/-- A single finite list suffices at every integer precision. The choice
from this list may depend on both the price and the requested precision. -/
def Credit (G : Filter (Money K)) (v : FinPlace K) (x : Obj K S) (r : Cost K) : Prop :=
  ∀ (I : Type) [Finite I] (L : Layout S I) (T : I → K), x = (Raw.of L T).obj →
    clears v L T G r

theorem zero (v : FinPlace K) (G : Filter (Money K)) (r : Cost K) :
    Credit G v (0 : Obj K S) r := by
  intro I _ L T e
  rw [show T = 0 from Raw.obj_zero.mp e.symm]
  exact ⟨{0},Eventually.of_forall fun _ _ => ⟨0,Finset.mem_singleton_self _,fun i => by simp,
    fun nz => (nz rfl).elim⟩⟩

theorem adapt {L : Layout S A} {T : A → K} (pay : clears v L T G r) :
    Credit G v (Raw.of L T).obj r := by
  intro B _ M V e
  rcases Raw.obj_eq.mp e.symm with ⟨i,li,ti⟩ | ⟨z,_⟩
  · obtain ⟨C,h⟩ := pay
    refine ⟨C.image (fun U => U ∘ i),h.mono ?_⟩
    intro p ok q
    obtain ⟨U,mem,cap,fee⟩ := ok q
    refine ⟨_,Finset.mem_image_of_mem _ mem,fun j => ?_,fun nz => ?_⟩
    · change ∀ b, V b = T (i b) at ti
      rw [ti]
      exact cap _
    have n : U ≠ 0 := fun e => nz (by simp [e])
    rw [show (Raw.of M (U ∘ i)).obj = (Raw.of L U).obj from
      Raw.obj_eq.mpr (.inl ⟨i,li,fun _ => rfl⟩)]
    exact fee n
  exact zero v G r _ M V (Raw.obj_zero.mpr z).symm

theorem Credit.weaken (h : Credit G v x r) (sub : ∀ᶠ p in G, r p ≤ s p) :
    Credit G v x s := by
  intro I _ L T eq
  obtain ⟨C,ok⟩ := h _ L T eq
  refine ⟨C,?_⟩
  filter_upwards [ok,sub] with p atp le q
  obtain ⟨U,i,e,b⟩ := atp q
  exact ⟨_,i,e,fun nz => (b nz).trans le⟩

/-- The root uses the two corrections zero and one, at every precision. -/
theorem unit (v : FinPlace K) {Z : Kit K} (base : G ≤ paper Z) :
    Credit G v (1 : Obj K S) (fun _ => 0) := by
  let L := Layout.subsingle (↥S) Unit
  let T := fun _ : Unit => (1:K)
  apply adapt (L:=L) (T:=T)
  refine ⟨{0,T},?_⟩
  filter_upwards [(paper_one Z).filter_mono base] with p hp q
  by_cases pos : 0 < q
  · refine ⟨0,Finset.mem_insert_self ..,fun i => ?_,fun nz => (nz rfl).elim⟩
    simpa [T] using WithZero.exp_le_exp.mpr (show (0:ℤ) ≤ q-1 by omega)
  refine ⟨T,by simp,fun i => by simp,fun _ => ?_⟩
  change height (1 : Obj K S) p + _ ≤ 0
  rw [height,map_one,hp,zero_mul,zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt pos)
    (log_nonneg v.one_lt_step.le)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
