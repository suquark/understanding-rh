module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Basic
public import RH.Tensor.Cost.Labels

/-! One signed comparison per inequality. No price is evaluated by the menu builder. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open TensorPrice Cube
open scoped Classical
variable {K S : Type} [Field K]

namespace Panel

/-- At the unit price, compare the price difference with the indicated ceiling. -/
abbrev Row (K S : Type) [Field K] (V : Type) := Menu K S × Menu K S × V

def note (x : Obj K S) : Menu K S :=
  if h : x = 0 then 1 else Menu.single x h

def rows (d : S → S → ℝ) (F : List (S × S)) (G : List (Obj K S × ℝ)) : List (Row K S ℝ) :=
  let E := fun i : S × S => note (Raw.edge K i.1 i.2 (Fin 2)).obj
  F.map (fun i => (E i,1,d i.1 i.2)) ++
    F.map (fun i => (1,E i,-d i.1 i.2)) ++ G.map (fun w => (note w.1,1,w.2))

/-- One common power of the unit covers every positive threshold. -/
def pad (L : List (Row K S ℤ)) : ℕ :=
  L.foldr (fun u n => max (u.2.2).toNat n) 0

lemma cover (L : List (Row K S ℤ)) :
    ∀ u ∈ L, u.2.2 ≤ (pad L : ℤ) := by
  induction L with
  | nil => simp
  | cons u l ih =>
    simp only [pad, List.foldr_cons, List.forall_mem_cons] at *
    constructor
    · omega
    · intro v hv
      exact (ih v hv).trans (Int.ofNat_le.mpr (le_max_right _ _))

/-- X contains all right sides. Each alternative replaces just one right
side by its left side and changes the common power of A. -/
def build (A : Menu K S) (m N : ℕ) :
    List (Row K S ℤ) → Menu K S × Menu K S
  | [] => (1,A^N)
  | u :: l =>
    let t := build A m N l
    (t.1*u.2.1^m, t.2*u.2.1^m ⊔ t.1*u.1^m*A^((N:ℤ)-u.2.2).toNat)

end Panel

/-- Repeating one row at a time suffices, uniformly for all prices. -/
def repeatRows (z : Menu K S) (n : ℕ) : Menu K S := by
  refine ⟨_, z.finite.image (fun x => x^n), ?_⟩
  obtain ⟨x,h,hx⟩ := z.live
  exact ⟨_,⟨x,h,rfl⟩,pow_ne_zero n hx⟩

open Panel

/-- The first h rows bound all distances to a common vertex. Their
largest integer cap alone fixes the amplification needed off the window. -/
def copies (l r m b h : ℕ) (I : List (Panel.Row K S ℤ)) : ℕ :=
  l + r * b * (pad (I.take h) / m + 1)

/-- Form three menus directly from the reference row and the alternatives.
Only powers of one alternative occur. -/
def outputs [Fintype S] (A : Menu K S) (n r m h : ℕ) (I : List (Panel.Row K S ℤ)) :=
  let k := copies (n+4) r m (Fintype.card S) h I
  let P := build A m (pad I) I
  let x := P.1*A^(pad I)
  (A^(n+1)*x^(2*k),A^4*x^k*repeatRows P.2 k,A^n*repeatRows P.2 (2*k))

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
