module
public import RH.Digits.Recovery.Signals.LabelBook
public import RH.Certificates.Moves.RawCode
public import RH.Prices.Views.Push

/-! A row has one letter per observation. Each alphabet is computed
before taking the product. Rows need not represent feasible observations. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis DigitLabels Certified
namespace ExactPrice.Offset
namespace Columns

variable {X : Type} {m : ℕ}

def product : (m : ℕ) → (Fin m → List ℕ) → List (Fin m → ℕ)
  | 0, _ => [Fin.elim0]
  | n+1, f => (f 0).flatMap fun h =>
      (product n (fun i => f i.succ)).map (fun t => Fin.cons h t)

theorem mem_product (f : Fin m → List ℕ) (x : Fin m → ℕ) :
    x ∈ product m f ↔ ∀ i, x i ∈ f i := by
  induction m with
  | zero =>
    have e : x = Fin.elim0 := funext fun i => Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i,fun _ => List.mem_singleton.mpr e⟩
  | succ n ih =>
    rw [product,List.mem_flatMap]
    constructor
    · rintro ⟨h,hh,ht⟩
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ht
      intro i
      cases i using Fin.cases with
      | zero => exact hh
      | succ i => simpa only [Fin.cons_succ] using (ih _ t).mp mt i
    · intro h
      refine ⟨x 0,h _,List.mem_map.mpr ⟨fun i => x i.succ,(ih _ _).mpr (fun i => h _),?_⟩⟩
      funext i
      cases i using Fin.cases <;> simp

variable (a : Labels X) (read : Fin m → X → ℕ)

def rows := (product m (fun i => (a.all.map (read i)).dedup)).dedup

lemma mem_rows {t : Fin m → ℕ} :
    t ∈ rows a read ↔ ∀ i, ∃ x, read i x = t i := by
  simp only [rows,List.mem_dedup,mem_product,List.mem_map,a.cover,true_and]

def dye (i : Fin m) (k : Fin (rows a read).length) := (rows a read).get k i

lemma dye_ok : ColorLaw (dye a read) := by
  constructor
  · intro k l h
    exact List.nodup_iff_injective_get.mp (List.nodup_dedup _) (funext h)
  · intro _ f
    let c := fun i => dye a read i (f i)
    have hc : c ∈ rows a read := by
      refine (mem_rows a read).mpr fun i => ?_
      exact (mem_rows a read).mp (List.get_mem (rows a read) (f i)) i
    exact ⟨Column.index _ _ hc,fun i => congrFun (Column.at_index _ _ hc) i⟩

def position (x : X) : Fin (rows a read).length :=
  Column.index (rows a read) (fun i => read i x)
    ((mem_rows a read).mpr fun _ => ⟨x,rfl⟩)

lemma color (x : X) (i : Fin m) : dye a read i (position a read x) = read i x :=
  congrFun (Column.at_index _ (fun i => read i x) ((mem_rows a read).mpr fun _ => ⟨x,rfl⟩)) i

variable (z : X → ℤ)

def coeff (k : Fin (rows a read).length) :=
  let := a.census
  ∑ x : X, if position a read x = k then z x else 0

def cell : RawCode where
  n := (rows a read).length
  m := m
  site := fun _ => 0
  color := dye a read
  coeff k := (coeff a read z k : ℚ)
  ok := dye_ok a read

theorem as_push : coeff a read z = View.push (position a read) z := by
  let := a.census
  funext k
  exact (View.push_apply _ _ _).symm

end Columns
end ExactPrice.Offset
end
