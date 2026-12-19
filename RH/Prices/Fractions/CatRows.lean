module
public import RH.Prices.Fractions.FourBounds

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx FiniteRoutes
variable {A : Rows K I} {o z a b : I} {x : Bool → I} {p : Bool → I} {q : I} {t M ε : ℝ}

/-- Take a single cell in a finite partition of four edge prices. -/
lemma chooseBox (A : Rows K I) (a b o z : I) {δ : ℝ} (hp : 0 < δ) :
    ∃ C : Rows K I, C.rows ≤ A.rows ∧
      ∀ᶠ p in C.rows, C.sees (fun e => FourBounds (distTable p) e a b o z δ) := by
  let w (i j : I) := (Raw.edge K i j (Fin 2)).obj
  let s := ({w z o,w a b,w z a,w z b} : Finset (Obj K I))
  obtain ⟨G,u,h,sub,_,top,cell⟩ :=
    localize (F:=A.rows) A.laws.nonneg A.cap s hp
  let C : Rows K I :=
    ⟨G,h,smaller A.laws sub,fun x => (A.cap x).imp fun _ m => m.filter_mono sub⟩
  have bound : ∀ᶠ p in G, ∀ x ∈ s, p x ≤ (u x:ℝ) :=
    (eventually_all_finset s).mpr fun x _ => top x
  refine ⟨C,sub,?_⟩
  filter_upwards [bound,cell] with p l m
  filter_upwards [bound,cell] with q r n
  have cmp (x : Obj K I) (hx : x ∈ s) := (l x hx).trans (n x hx)
  have rev (x : Obj K I) (hx : x ∈ s) := (r x hx).trans (m x hx)
  exact ⟨cmp _ (by simp [s,w]),cmp _ (by simp [s,w]),rev _ (by simp [s,w]),rev _ (by simp [s,w])⟩

variable [Fintype I]

theorem Rows.square (A : Rows K I) (a b o z : I) (ht : t ∈ Set.Icc 0 1)
    (line : A.sees fun d => Between d a b o t) (ε : ℝ) (he : 0 < ε) :
    A.sees fun d => sqBound d a b o z t ε := by
  obtain ⟨M,mp,cap⟩ := A.diameter
  let δ := ε/(12*M)
  have pos : 0 < δ := by unfold δ;positivity
  have fee : 3*(δ*(2*M)) ≤ ε/2 := by unfold δ; field_simp; norm_num
  by_contra bad
  have neg : ∃ᶠ p in A.rows, ¬ sqBound (distTable p) a b o z t ε :=
    fun g => bad (g.mono fun _ m => not_not.mp m)
  let B := A.refine (P:=fun d => ¬ sqBound d a b o z t ε) neg
  obtain ⟨C,sub,cell⟩ := chooseBox B a b o z pos
  have u : C.rows ≤ A.rows := sub.trans inf_le_left
  have v : B.sees (fun d => ¬ sqBound d a b o z t ε) :=
    Rows.here (P:=fun d => ¬ sqBound d a b o z t ε) neg
  have w : C.sees (fun d => ∀ i j, d i j ≤ M) := cap.filter_mono u
  obtain ⟨p,n,g,r,s⟩ := ((v.filter_mono sub).and (cell.and (C.meaning.and w))).exists
  obtain ⟨d,m,upper,bounds,ok⟩ := realizeSq C a b o z (fourKeep K (distTable p) a b o z δ)
    (t:=t) (fun _ _ f h k l m => m.step f h k l) g (line.filter_mono u) w ht (half_pos he)
  exact n (bounds.compare r m s upper ht pos.le fee ok)

theorem cat [F.NeBot] (law : Sheet F id) (cap : Bounded F) (a b c z : I)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (h : ∀ᶠ p in F, Between (distTable p) a b c t)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in F, distTable p z c^2 ≤ (1-t)*distTable p z a^2 + t*distTable p z b^2 -
      t*(1-t)*distTable p a b^2 + ε :=
  Rows.square ⟨F,inferInstance,law,cap⟩ a b c z ht h ε he

end InsertRows
