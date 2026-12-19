module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Labels.Holds
public import RH.Geometry.Width.Cell
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {E D : Type}

/-- A proof that a central label can be copied at zero additional cost
on every set whose support fits inside the given directional bound. -/
inductive Knows (V : View Plane E) (q : ℕ) :
    {G : Type} → (E → G) → (Plane → ℝ) → Prop where
  | zero {G : Type} [Zero G] {f : Plane → ℝ} :
      Knows V q (0 : E → G) f
  | of_holds {G : Type} {x : E → G} {f : Plane → ℝ}
      (s : Finset Plane) (hx : ∀ a ∈ s, V.center.Holds a x)
      (hf : ∀ P, f P ≤ 0 ∨ ∃ a ∈ s, f P ≤ ⟪a, P⟫) :
      Knows V q x f
  | weaken_pos {G : Type} {x : E → G} {f g : Plane → ℝ}
      (hx : Knows V q x f) (hg : ∀ P, g P ≤ max (f P) 0) : Knows V q x g
  | compute {G H I : Type} {x : E → G} {y : E → H} {f : Plane → ℝ}
      (hx : Knows V q x f) (hy : Knows V q y f) (op : G → H → I) :
      Knows V q (fun e => op (x e) (y e)) f
  | hull {G : Type} {x : E → G} {U W : Cell}
      (hx : Knows V q x U.support) (hy : Knows V q x W.support) :
      Knows V q x (U ⊔ W : Cell).support
  | complete {ι : Type} [Fintype ι] [Nonempty ι] {x : E → ZMod q} {U : Cell}
      {y : ι → E → ZMod q} {t : ι → Cell} {f : Plane → ℝ}
      (hx : Knows V q x U.support) (hy : ∀ i, Knows V q (y i) (t i).support)
      (sum : ∀ e, ∑ i, y i e = x e)
      (bound : ∀ P, f P ≤ U.support P ∨ ∀ i, f P ≤ (t i).support P) :
      Knows V q x f

namespace Knows
variable {V : View Plane E} {q : ℕ} {G : Type} {x y : E → G} {f g : Plane → ℝ}

lemma congr (hx : V.Knows q x f) (heq : ∀ e, x e = y e) : V.Knows q y f :=
  (funext heq : x = y) ▸ hx

lemma weaken (hx : V.Knows q x f) (hfg : ∀ P, g P ≤ f P) : V.Knows q x g :=
  hx.weaken_pos (fun P => le_sup_of_le_left (hfg P))

lemma of_holds_single {a : Plane} (hx : V.center.Holds a x) :
    V.Knows q x (fun P => max ⟪a, P⟫ 0) :=
  .of_holds {a} (by simpa using hx) (by
    intro P
    rcases le_total ⟪a, P⟫ 0 with h | h
    · exact Or.inl (max_le h le_rfl)
    · exact Or.inr ⟨a, by simp, max_le le_rfl h⟩)

abbrev OnCell (f : Plane → ℝ) := ∃ U : Cell, f = U.support

lemma join (hx : V.Knows q x f) (hy : V.Knows q x g) (hf : OnCell f) (hg : OnCell g) :
    V.Knows q x (f ⊔ g) := by
  obtain ⟨U,rfl⟩ := hf
  obtain ⟨W,rfl⟩ := hg
  exact (hx.hull hy).weaken fun P => by rw [Cell.support_sup]; exact le_rfl

lemma map {H : Type} (hx : V.Knows q x f) (u : G → H) : V.Knows q (u ∘ x) f :=
  hx.compute hx (fun a _ => u a)

lemma add [Add G] (hx : V.Knows q x f) (hy : V.Knows q y f) : V.Knows q (x+y) f :=
  hx.compute hy (·+·)

lemma sub [Sub G] (hx : V.Knows q x f) (hy : V.Knows q y f) : V.Knows q (x-y) f :=
  hx.compute hy (·-·)

lemma mul [Mul G] (hx : V.Knows q x f) (hy : V.Knows q y f) : V.Knows q (x*y) f :=
  hx.compute hy (·*·)

lemma const_mul [Mul G] (hx : V.Knows q x f) (a : G) :
    V.Knows q (fun e => a*x e) f := hx.map (a*·)

lemma zsmul [AddCommGroup G] (hx : V.Knows q x f) (n : ℤ) : V.Knows q (n • x) f :=
  hx.map (n • ·)

lemma sum [AddCommMonoid G] {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (∑ i ∈ s, x i) f :=
  s.sum_induction x (fun y => V.Knows q y f) (fun _ _ => Knows.add) zero hx

lemma pi {ι : Type} [Finite ι] {A : ι → Type} [∀ i, AddCommGroup (A i)]
    {x : E → ∀ i, A i} (hx : ∀ i, V.Knows q (fun e => x e i) f) : V.Knows q x f := by
  classical
  let := Fintype.ofFinite ι
  refine (sum (s := Finset.univ)
    (x:=fun i e => Pi.single i (x e i)) (fun i _ => (hx i).map (Pi.single i))).congr ?_
  intro e
  rw [Finset.sum_apply]
  exact Finset.univ_sum_single _

lemma comap_of_le (hx : V.Knows q x f)
    (t : D → E) {W : View Plane D} (h : V.comap t ≤ W.center) :
    W.Knows q (x ∘ t) f := by
  induction hx with
  | zero => exact .zero
  | of_holds s hx hf => exact .of_holds s (fun _ ha => (hx _ ha).pull_center h) hf
  | weaken_pos _ hg ih => exact ih.weaken_pos hg
  | compute _ _ op ih ig => exact ih.compute ig op
  | hull _ _ ih ig => exact ih.hull ig
  | complete _ _ e b ih ig => exact ih.complete ig (fun a => e (t a)) b

lemma mono {W : View Plane E} (hx : V.Knows q x f) (h : V ≤ W) :
    W.Knows q x f := hx.comap_of_le id (h.trans le_sup_left)

end Knows
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
