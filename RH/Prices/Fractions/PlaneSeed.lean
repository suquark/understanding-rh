module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Interpolate.Alignment
public import RH.Prices.Fractions.PickTriangle
public import RH.Prices.Fractions.ScalePlacement

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx FiniteRoutes
variable {A : Rows K I} {o z a b : I} {x : Bool → I} {p : Bool → I} {q : I} {t M ε : ℝ}

/-- The longer part of the prescribed division determines one triangle
before any new marks are requested. Its lengths may still vary by row. -/
theorem Rows.seed_on_grid [Fintype I] (A : Rows K I) (estimate : Uniform.GridEstimate K) (a b o z : I) {r : ℝ} (hr : 0 < r)
    (ht : t ∈ Set.Icc 0 1) (line : A.sees fun d => Between d a b o t)
    (gap : A.sees fun d => bothGaps d a b o z r)
    (cap : A.sees fun d => ∀ i j, d i j ≤ 1) :
    (ShortFit.allowedKit K).Seed := by
  let X := longer a b t
  obtain ⟨B,sharp,h⟩ := stabilize A o X X z
    (Retained.both (Retained.part a b o t) (keepGaps K a b o z r))
    (fun _ _ f g s l => ⟨s.segment f g l.1,l.2.step s⟩) (line.and gap) cap
  let O := leftEnd o
  let Z := leftEnd z
  let Y := leftEnd X
  have seg : B.sees fun d => Between d (leftEnd a) (leftEnd b) O t :=
    h.mono fun _ u => u.1.1
  have zero : B.sees fun d => Between d Z Z Z t :=
    B.meaning.mono fun _ m => by simp [Between,m.self]
  have tri : B.sees fun d => d Y Z + r ≤ d O Y + d O Z ∧
      d O Y + r ≤ d O Z + d Y Z ∧ d O Z + r ≤ d O Y + d Y Z := by
    filter_upwards [h,sharp.joint ht seg zero,B.meaning] with p w cv m
    exact longMargins (a:=a) (b:=b) (o:=o) (z:=z) (t:=t)
      (onList m leftEnd) w.1.1 w.1.2 cv hr
  have arm : ExactHalf B O Y Z (halfEnd X) (halfEnd z) :=
    ⟨h.mono fun _ f => f.2.1.mid _,h.mono fun _ f => f.2.1.mid _,h.mono fun _ f => f.2.2.2.1⟩
  obtain ⟨g⟩ := B.diagram O Z (fun _ : Unit => Y)
  have limits := g.old (Retained.pull (Retained.top (I:=I) 1) leftEnd)
    (h.mono fun _ f => f.2.2.1)
  have gaps := g.old (Retained.both
    (Retained.le (fun d => d Y Z + r) (fun d => d O Y + d O Z))
    (Retained.both (Retained.le (fun d => d O Y + r) (fun d => d O Z + d Y Z))
      (Retained.le (fun d => d O Z + r) (fun d => d O Y + d Y Z)))) tri
  have wide : ∀ᶠ d in g.tests, Wide (view O Z (fun _ : Unit => Y) () d) r := by
    filter_upwards [limits,gaps] with d top good
    simp only [Wide,view,Distance.pull,siteO,siteX,siteZ]
    exact ⟨top o X,top o z,top X z,good⟩
  have top := h.mono fun _ f => f.2.2.1
  have regular := g.regular arm (top.mono fun _ b => b o X)
    (top.mono fun _ b => b o z) (top.mono fun _ b => b X z)
  intro J _ _ u ε hε
  exact regular.seed estimate hr (g.wide_scales arm wide) u ε hε

open GridApprox Book Schedule

/-- The four-point arithmetic input suffices for the entire trial,
including all tensor rules requested together with the plane distances. -/
theorem seed_from_grid (K : Type) [Field K] [CharZero K] (estimate : Uniform.GridEstimate K)
    {D R : ℕ}
    (hD : 0 < D) (fail : Square.Failures D R) : (ShortFit.allowedKit K).Seed := by
  obtain ⟨F,_,law,rows⟩ := Unfixed.four K hD fail
  have cap : Bounded F := by
    intro x
    have c : ∀ᶠ p : Obj K (Fin 4) → ℝ in F, p (coin K (Fin 4)) ≤ 1 :=
      rows.mono fun _ h => h.1.le
    exact ⟨_,(law.covers c x).mono fun _ h => h.2⟩
  let A : Rows K (Fin 4) := ⟨F,inferInstance,law,cap⟩
  let P (j : Fin (4*D+1)) (d : Distance (Fin 4)) :=
    offset d (ratio D j) ∈ Set.Icc 0 (1/(D:ℝ)/2)
  have cover : ∀ᶠ p in A.rows, ∃ j, P j (distTable p) :=
    rows.mono fun _ h => pick hD h.2.1 h.2.2
  obtain ⟨j,hj⟩ := (frequently_exists (p:=fun j p => P j (distTable p))).mp cover.frequently
  let B := A.refine (P:=P j) hj
  let t : ℝ := ratio D j
  have ht : (ratio D j:ℝ) ∈ Set.Icc 0 1 := by
    obtain ⟨l,u⟩ := ratio_range hD j
    exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩
  let i : Fin 4 → Fin 4 ⊕ Unit := Sum.inl
  let o : Fin 4 ⊕ Unit := .inr ()
  let a := Sum.elim (id : Fin 4 → Fin 4) (fun _ : Unit => (0:Fin 4))
  let b := Sum.elim (id : Fin 4 → Fin 4) (fun _ : Unit => (2:Fin 4))
  obtain ⟨G,live,s,h,_,pres,_,geo⟩ := geometry i a b (fun _ => rfl) (fun _ => rfl)
    (ratio D j) (ratio_range hD j) B.laws B.cap
  let C : Rows K (Fin 4 ⊕ Unit) := ⟨G,live,s,h⟩
  have keep : Keeps B i C := preserves_dist pres
  have gap : B.sees (separated D) := (rows.mono fun _ h => h.2.2).filter_mono inf_le_left
  have balance : B.sees (P j) := Rows.here (P:=P j) hj
  have sides (x y : Fin 4) (ok : B.sees fun d =>
      d 0 x + d 2 y + 1/(D:ℝ) ≤ d 0 2 + d 1 3) :=
    keep.le (fun d => d 0 x + d 2 y + 1/(D:ℝ)) (fun d => d 0 2 + d 1 3) ok
  have u := sides 1 3 (gap.mono fun _ g => (add_le_add_left (le_max_left _ _) _).trans g.2)
  have v := sides 3 1 (gap.mono fun _ g => (add_le_add_left (le_max_right _ _) _).trans g.2)
  have test : LinearTest (fun d => offset d t) :=
    .sub (.add (.sub (.edge 0 1) (.edge 2 1)) (.edge 0 2)) (.mul (2*t) (.edge 0 2))
  have w := keep.le (fun _ => 0) (fun d => offset d t) (balance.mono fun _ h => h.1)
  have y := keep.le (fun d => offset d t) (fun _ => 1/(D:ℝ)/2) (balance.mono fun _ h => h.2)
  let Q (k : Bool) (d : Distance (Fin 4 ⊕ Unit)) :=
    bothGaps d (i 0) (i 2) o (i (side k)) (1/(D:ℝ)/4)
  have choices : ∀ᶠ p in C.rows, ∃ k, Q k (distTable p) := by
    filter_upwards [geo,u,v,w,y] with p law l r low high
    exact choose_side (i:=i) (o:=o) (g:=1/(D:ℝ)) law.1 (law.2.1 o)
      (by rw [← max_add_add_right]; exact max_le l r) ⟨low,high⟩ (by positivity)
  obtain ⟨k,hk⟩ := (frequently_exists (p:=fun k p => Q k (distTable p))).mp choices.frequently
  let W := C.refine (P:=Q k) hk
  have top : C.sees fun d => ∀ x y, d x y ≤ 1 := by
    filter_upwards [geo,(Retained.top 1) keep (gap.mono fun _ h => h.1)] with p law lim x y
    exact (law.2.2 x y).trans ((add_le_add (mul_le_mul_of_nonneg_left (lim _ _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (lim _ _) ht.1)).trans (by ring_nf; exact le_rfl))
  let f : Fin 4 → Fin 4 ⊕ Unit := ![i 0,i 2,o,i (side k)]
  apply (W.read f 1 zero_le_one).seed_on_grid estimate 0 1 2 3 (r:=1/(D:ℝ)/4) (by positivity) ht
  · apply Rows.read_iff.mpr
    simp only [one_mul]
    exact (geo.mono fun _ h => h.2.1 o).filter_mono inf_le_left
  · apply Rows.read_iff.mpr
    simp only [one_mul]
    exact Rows.here (P:=Q k) hk
  · apply Rows.read_iff.mpr
    simp only [one_mul]
    exact (top.mono fun _ h x y => h (f x) (f y)).filter_mono inf_le_left

end InsertRows
