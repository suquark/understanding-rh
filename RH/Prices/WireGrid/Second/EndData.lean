module
public import RH.Prices.WireGrid.First.ShiftChart
public import RH.Prices.WireGrid.Data.FarData

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Finset
open scoped Classical
namespace FiniteStock.Shifts.Second

abbrev Cell (ι : Type) (m : ℕ) := Slots ι m
abbrev Face {ι : Type} (e : ι × ι) (m : ℕ) := {d : ι × ι // d ≠ e} → Fin (m+1)
abbrev Base (ι I : Type) := Option I ⊕ Far.End ι

structure Arms (ι I : Type) where
  rho : Option I → Far.End ι → ℚ
  cap : ι × ι → ℚ
  pos : ∀ x e, 0 < rho x e
  joint : ∀ x e, rho x (e,false) + rho x (e,true) ≤ cap e

variable {ι I T : Type} {n m : ℕ}

def line (e : ι × ι) (j : Face e m) (k : Fin (m+1)) : Cell ι m :=
  fun d => if h : d = e then k else j ⟨d,h⟩

variable [Fintype ι]

def Arms.bill (A : Arms ι I) (R : Chart ι I n) (e : ι × ι) : ℚ :=
  ((Fintype.card (ι × ι):ℚ)-1)*A.cap e +
    A.rho (some (R.left e)) (e,false) + A.rho (some (R.right e)) (e,true)

variable (K : Type) [Field K]

def plugs (R : Chart ι I n) (g : Cell ι m → I → T) (anchor : Far.End ι → T) : Obj K T :=
  ∏ e : ι × ι, ∏ j : Face e m,
    (Raw.edge K (g (line e j 0) (R.left e)) (anchor (e,false)) (Fin 2)).obj *
    (Raw.edge K (g (line e j (Fin.last m)) (R.right e)) (anchor (e,true)) (Fin 2)).obj

theorem plugs_ne (R : Chart ι I n) (g : Cell ι m → I → T) (anchor : Far.End ι → T) :
    plugs K R g anchor ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun e _ => prod_ne_zero_iff.mpr fun j _ => ?_
  exact mul_ne_zero (Raw.edge_ne _ _ _ _) (Raw.edge_ne _ _ _ _)

end FiniteStock.Shifts.Second
end
