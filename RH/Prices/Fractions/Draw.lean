module
public import RH.Prices.Fractions.ParallelMarks

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J L : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx FiniteRoutes
variable {A : Rows K I} {B : Rows K J} {o z : I} {x : L → I} {p : L → I} {q : I}

abbrev Board (I L : Type) := I ⊕ (L × V)
abbrev src (i : I) : Board I L := .inl i

/-- For each actual triangle request one copy of the marks. The square
estimate uses Bool, whereas a single predetermined triangle uses Unit. -/
def site (o z : I) (x : L → I) (i : L) (u : V) : Board I L :=
  if u = (0,0) then src o else if u = (1,0) then src (x i) else
    if u = (0,1) then src z else .inr (i,u)

@[simp] lemma siteO (o z : I) (x : L → I) (i : L) :
    site o z x i (0,0) = src o := by simp [site]
@[simp] lemma siteX (o z : I) (x : L → I) (i : L) :
    site o z x i (1,0) = src (x i) := by simp [site]
@[simp] lemma siteZ (o z : I) (x : L → I) (i : L) :
    site o z x i (0,1) = src z := by simp [site]

abbrev Canvas (I L : Type) (s : Finset V) := Expanded I (L × ↥s)

/-- Only the positions in the finite request have to be drawn.
Unused positions can be sent to the old origin. -/
theorem Rows.draw [Fintype I] [Fintype L] (A : Rows K I) (o z : I) (x : L → I) (s : Finset V) :
    ∃ (B : Rows K (Canvas I L s)) (f : Board I L → Canvas I L s),
      Sharp B ∧ Keeps A (f ∘ src) B ∧
        ∀ i u, u ∈ s → u ∈ U →
          Mark B (f (src o)) (f (src (x i))) (f (src z)) (f (site o z x i u)) u := by
  have : Nonempty I := ⟨o⟩
  let r := L × ↥s
  let atU (j : r) : V := if j.2.val ∈ U then j.2.val else (0,0)
  have legal (j : r) : atU j ∈ U := by unfold atU; split; assumption; norm_num [U]
  obtain ⟨C,g,k,h⟩ := A.plot (fun _ => o) (fun j => x j.1) (fun _ => z) atU legal
  let f : Board I L → Canvas I L s := Sum.elim (anchor r)
    (fun j => if w : j.2 ∈ s then dotAt I (j.1,⟨j.2,w⟩) else anchor r o)
  refine ⟨C,f,g,k,fun i u hu hv => ?_⟩
  obtain ⟨ho,hx,hz⟩ := vertices C (f (src o)) (f (src (x i))) (f (src z))
  by_cases l : u = (0,0)
  · rw [l,siteO]; exact ho
  by_cases m : u = (1,0)
  · rw [m,siteX]; exact hx
  by_cases n : u = (0,1)
  · rw [n,siteZ]; exact hz
  have pos : f (site o z x i u) = dotAt I (i,(⟨u,hu⟩ : ↥s)) := by
    simp [site,l,m,n,f,hu]
  rw [pos]
  have hv' := h (i,⟨u,hu⟩)
  rw [show atU (i,⟨u,hu⟩) = u from ite_eq_left hv] at hv'
  exact hv'

lemma pulledRoutes {d : Distance I} {ε : ℝ} (h : Routes d ε) (f : J → I) :
    Routes (d.pull f) ε :=
  ⟨onList h.toIsPseudo _,fun ht hu a b c e k l m n =>
    h.two_routes ht hu (f a) (f b) (f c) (f e) (f k) (f l) (f m) (f n)⟩

end InsertRows
