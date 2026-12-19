import RH.Geometry.Reflection.Rows.Sharp
universe u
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

variable {F : Filter (Obj K S → ℝ)}

lemma mono (law : Sheet F id) {A B : Finset S} (h : A ⊆ B) :
    ∀ᶠ q in F, width q A ≤ width q B := by
  apply law.res
  apply Raw.label_drop
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨_,h x.property⟩,rfl⟩

lemma pair [DecidableEq S] (law : Sheet F id) (x y : S) :
    ∀ᶠ q in F, width q {x,y} = distTable q x y := by
  simp only [distTable,Raw.edge_label]
  refine (label law (fun i : Bool => if i then y else x) {x,y} ?_).mono (fun _ e => e.symm)
  ext z
  simp only [Set.mem_range,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨b,rfl⟩
    cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

lemma edge_le [DecidableEq S] (law : Sheet F id) {A : Finset S} {x y : S}
    (hx : x ∈ A) (hy : y ∈ A) : ∀ᶠ q in F, distTable q x y ≤ width q A := by
  filter_upwards [pair law x y,mono law (show ({x,y} : Finset S) ⊆ A by
      intro z m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> assumption)]
    with q e l
  exact e.symm.trans_le l

theorem prodValue (law : Sheet F id) {I : Type*} (s : Finset I)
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

theorem bounded_star [Fintype S] (law : Sheet F id) (x : S)
    (priced : ∀ y : S, ∃ c : ℝ, ∀ᶠ q in F, distTable q y x ≤ c) : Bounded F := by
  choose c hc using priced
  have cap : ∀ᶠ q in F, q (coin K S) ≤ ∑ y, c y := by
    filter_upwards [eventually_all.mpr hc,
      law.res (broadcast x (id : S → S)),
      prodValue law Finset.univ (fun y => (Raw.edge K y x (Fin 2)).obj)
        (fun _ _ => Raw.edge_ne _ _ _ _)] with q b l e
    exact l.trans (e.trans_le (Finset.sum_le_sum fun y _ => b y))
  intro a
  exact ⟨_,(law.covers cap a).mono fun _ b => b.2⟩

/-- A bound for one binary label on each page controls all prices.
The target can supply the one optional site outside both pages. -/
theorem bounded_pages [Fintype S] [DecidableEq S] (law : Sheet F id)
    {A B : Finset S} {o x y : S} (xa : x ∈ A) (ya : y ∈ A) (xb : x ∈ B)
    (all : ∀ z : S, z = o ∨ z ∈ A ∨ z ∈ B)
    {T : Obj K S} (off : o ∈ B ∨ T.Res (Raw.edge K o y (Fin 2)).obj)
    {a b M : ℝ} (a₁ : ∀ᶠ q in F, width q A = a)
    (b₁ : ∀ᶠ q in F, width q B = b) (cost : ∀ᶠ q in F, q T ≤ M) : Bounded F := by
  refine bounded_star law x ?_
  have l (z : S) (m : z ∈ A) : ∀ᶠ q in F, distTable q z x ≤ a := by
    filter_upwards [edge_le law m xa,a₁] with _ k e using k.trans_eq e
  have r (z : S) (m : z ∈ B) : ∀ᶠ q in F, distTable q z x ≤ b := by
    filter_upwards [edge_le law m xb,b₁] with _ k e using k.trans_eq e
  intro z
  rcases all z with rfl|hz|hz
  · rcases off with h|h
    · exact ⟨b,r _ h⟩
    refine ⟨M+a,?_⟩
    filter_upwards [law.res h,cost,l _ ya,Unfixed.pseudo law] with q e t hy d
    exact (d.triangle _ y x).trans (add_le_add (e.trans t) hy)
  · exact ⟨a,l _ hz⟩
  · exact ⟨b,r _ hz⟩

end FiniteReflection
