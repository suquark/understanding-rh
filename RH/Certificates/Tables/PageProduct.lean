module
public import RH.Certificates.Tables.PageTask

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead

def gridOne : RawCode where
  n := 1
  m := 0
  site := Fin.elim0
  color := Fin.elim0
  coeff := fun _ => 1
  ok := ⟨fun _ _ _ => Subsingleton.elim ..,fun i _ => ⟨i,fun r => Fin.elim0 r⟩⟩

theorem gridOne_eq {K : Subfield ℂ} (w : ℚ ≃+* K) :
    Watch.place (gridOne.obj w) = 1 := by
  refine Raw.obj_eq.mpr (.inl ⟨Equiv.ofUnique (Fin 1) Unit,fun _ _ _ _ => trivial,?_⟩)
  exact fun _ => map_one w

variable (x y : RawCode)

def pairIndex : Fin (x.n*y.n) ≃ (Fin x.n × Fin y.n) :=
  (@finProdFinEquiv x.n y.n).symm
def splitIndex : Fin (x.m+y.m) ≃ (Fin x.m ⊕ Fin y.m) :=
  (@finSumFinEquiv x.m y.m).symm

def pairColor (i : Fin (x.m+y.m)) (j : Fin (x.n*y.n)) : ℕ :=
  Sum.elim (fun r => x.color r (pairIndex x y j).1)
    (fun r => y.color r (pairIndex x y j).2) (splitIndex x y i)

theorem pairLaw : ColorLaw (pairColor x y) := by
  let e := pairIndex x y
  let g := splitIndex x y
  constructor
  · intro i j h
    apply e.injective
    apply Prod.ext
    · apply x.ok.1
      intro r
      simpa [pairColor,g,e] using h (g.symm (.inl r))
    · apply y.ok.1
      intro r
      simpa [pairColor,g,e] using h (g.symm (.inr r))
  intro k f
  obtain ⟨a,ha⟩ := x.ok.2 (e k).1 fun r => (e (f (g.symm (.inl r)))).1
  obtain ⟨b,hb⟩ := y.ok.2 (e k).2 fun r => (e (f (g.symm (.inr r)))).2
  refine ⟨e.symm (a,b),?_⟩
  intro i
  obtain ⟨r,rfl⟩ := g.symm.surjective i
  cases r with
  | inl r => simpa [pairColor,g,e] using ha r
  | inr r => simpa [pairColor,g,e] using hb r

def gridProduct : RawCode where
  n := x.n*y.n
  m := x.m+y.m
  site := (Sum.elim x.site y.site) ∘ (splitIndex x y)
  color := pairColor x y
  coeff := tmul x.coeff y.coeff ∘ (pairIndex x y)
  ok := pairLaw x y

theorem gridProduct_eq {K : Subfield ℂ} (w : ℚ ≃+* K) :
    Watch.place ((gridProduct x y).obj w) = Watch.place (x.obj w) * Watch.place (y.obj w) := by
  let e := pairIndex x y
  let g := splitIndex x y
  refine Raw.obj_eq.mpr (.inl ⟨e,?_,fun _ => map_mul w _ _⟩)
  intro p i j hij
  change (∀ s : Grid, Survey.site s = p → ∀ r, (gridProduct x y).site r = s →
    pairColor x y r i = pairColor x y r j) at hij
  constructor
  · intro s hs r hr
    have hr' : (gridProduct x y).site (g.symm (.inl r)) = s := by
      simpa [gridProduct,g] using hr
    have ans := hij s hs _ hr'
    simp [pairColor,g] at ans
    exact ans
  · intro s hs r hr
    have hr' : (gridProduct x y).site (g.symm (.inr r)) = s := by
      simpa [gridProduct,g] using hr
    have ans := hij s hs _ hr'
    simp [pairColor,g] at ans
    exact ans

end Certified.RationalRead
end
