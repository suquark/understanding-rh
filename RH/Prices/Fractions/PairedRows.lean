module
public import RH.Prices.Fractions.SquareEstimate

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx FiniteRoutes
variable {A : Rows K I} {o z a b : I} {x : Bool → I} {p : Bool → I} {q : I} {t M ε : ℝ}

def ends (a b : I) (i : Bool) := if i then b else a

variable [Fintype I] {P : Distance I → Prop}

theorem pairRows (A : Rows K I) (a b o z : I)
    (can : Retained K P)
    (law : ∀ ⦃d e⦄, IsPseudo d → IsPseudo e → Contracts d e o →
      Between d a b o t → P d → P e)
    (ok : A.sees P) (line : A.sees fun d => Between d a b o t)
    (cap : A.sees fun d => ∀ i j, d i j ≤ M) :
    ∃ B : Rows K (I ⊕ I),
      (∀ i, ExactHalf B (leftEnd o) (leftEnd (ends a b i)) (leftEnd z)
        (halfEnd (ends a b i)) (halfEnd z)) ∧
      B.sees (fun d => Between d (leftEnd a) (leftEnd b) (leftEnd o) t) ∧
      B.sees (fun d => ∀ i j : I, d (leftEnd i) (leftEnd j) ≤ M) ∧
      B.sees (fun d => P (d.pull leftEnd)) := by
  obtain ⟨B,_,h⟩ := stabilize A o a b z (Retained.both (Retained.part a b o t) can)
    (fun _ _ f g s l => ⟨s.segment f g l.1,law f g s l.1 l.2⟩) (line.and ok) cap
  refine ⟨B,fun i => ⟨h.mono fun _ f => f.2.1.mid _,h.mono fun _ f => f.2.1.mid _,?_⟩,
    h.mono (fun _ f => f.1.1),h.mono (fun _ f => f.2.2.1),h.mono (fun _ f => f.1.2)⟩
  cases i
  · exact h.mono fun _ f => f.2.2.2.1
  · exact h.mono fun _ f => f.2.2.2.2

/-- This one-trial result lets the distances change when the trial is
set up. It only carries through the named affine inequalities. -/
theorem realizeSq (A : Rows K I) (a b o z : I)
    (can : Retained K P)
    (law : ∀ ⦃d e⦄, IsPseudo d → IsPseudo e → Contracts d e o →
      Between d a b o t → P d → P e)
    (ok : A.sees P) (line : A.sees fun d => Between d a b o t)
    (cap : A.sees fun d => ∀ i j, d i j ≤ M)
    (ht : t ∈ Set.Icc 0 1) (he : 0 < ε) :
    ∃ d : Distance I, IsPseudo d ∧ (∀ i j, d i j ≤ M) ∧ P d ∧ sqBound d a b o z t ε := by
  obtain ⟨B,gap,l,h,f⟩ := pairRows A a b o z can law ok line cap
  obtain ⟨g⟩ := B.diagram (leftEnd o) (leftEnd z) (leftEnd ∘ ends a b)
  obtain ⟨N,_,size⟩ := B.diameter
  have k := g.square (p:=halfEnd ∘ ends a b) (q:=halfEnd z) gap size l ht he
  have right := g.old (Retained.pull can leftEnd) f
  have upper := g.old (Retained.pull (Retained.top M) leftEnd) h
  obtain ⟨d,m,e,p,q⟩ := (g.metric.and (upper.and (right.and k))).exists
  exact ⟨d.pull (src ∘ leftEnd),onList m _,e,p,q⟩

end InsertRows
