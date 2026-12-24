module
public import RH.Prices.WireGrid.Direct.DirectRows
public import RH.Prices.WireGrid.Data.WireSale
public import RH.Prices.Height.Weights

/-! A row has one active column and can be produced locally on every
other column. The height and grade belong to the same integer row. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open TensorHeight.Spool WireTicket
open scoped Classical
namespace FiniteStock.Direct
variable {K U T S : Type} [Field K]

lemma pure_const (f : U → S) (X : Obj K U) (h : ∃ s, f = fun _ => s) :
    (1:Obj K S).Res (Obj.map f X) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨a,rfl⟩ := X.exists_rep
  have atS : (a.lay.map (fun _ => s)).At s a.val :=
    fun _ _ e => congrArg a.val (a.lay.separate fun i => e i rfl)
  exact Obj.Res.pure (r:=a.map (fun _ => s)) one_ne_zero atS.pure

private lemma place_power {X : Type} [Fintype X] {n : ℕ}
    (L : Layout U X) (v : (Fin n → X) → K) (f : U → T) :
    (Raw.of ((L.map f).pow n) v).obj = Obj.map f (Raw.of (L.pow n) v).obj := by
  change _ = (Raw.of ((L.pow n).map f) v).obj
  rw [Layout.pow,Layout.map_pi]

variable [NumberField K] [TensorHeight.Rows K] {d : Tariff K S}
  {T₀ : Obj K U} {Q : Finset (Obj K U × ℚ)} {r u : ℚ}

set_option maxHeartbeats 800000 in
theorem sale_tap (put : U → T) (h : T → S) (sale : Sale Q r T₀ u)
    (read : ∀ y ∈ Q, Affordable d (Obj.map (h ∘ put) y.1) ((y.2:ℝ)+1)) :
    ∃ P : Program (Obj.map put T₀) 0, ∀ n : ℕ, 0 < n → ∀ t (i : (P.tree.rows n).I),
      let X := (P.tree.rows n).obj (P.L.pow n) t i
      X ≠ 0 → Affordable d (Obj.map h X) (n*(u:ℝ)-r*((P.tree.rows n).grade t i:ℝ)) ∧
        ∀ f : T → S, (∃ s, f ∘ put = fun _ => s) → (1:Obj K S).Res (Obj.map f X) := by
  cases sale with
  | @table A X instA instX L v s u hv b hb w sum ok cols =>
  rw [Obj.map_map]
  let g := h ∘ put ∘ s
  let R : Program (Obj.map (put ∘ s) (Raw.of L v).obj) 0 :=
    ⟨X,L.map (put ∘ s),v,.refl _,_,TensorHeight.Basis.graded hv b hb w sum ok⟩
  refine ⟨R,fun n _ t i nz => ?_⟩
  let a := (w t).term n i.val
  let row := (Raw.of ((L.map (put ∘ s)).pow n) a).obj
  have eq : row = Obj.map (put ∘ s) (Raw.of (L.pow n) a).obj := place_power ..
  constructor
  · have paid (y) (hy : y ∈ quotes L r u (w t) 0) :
        Affordable d (Obj.map g y.1) ((y.2:ℝ)+1) := by
      have rel := read _ (cols t (Finset.mem_image_of_mem _ hy))
      change Affordable d (Obj.map (h ∘ put) (Obj.map s y.1)) ((y.2:ℝ)+1) at rel
      rwa [Obj.map_map] at rel
    have fee := coefficient g (w t) paid n i.val
    have mapped : Obj.map h row = (Raw.of ((L.map g).pow n) a).obj := by
      rw [eq,Obj.map_map,place_power]
    change TermFee d (Raw.of ((L.map g).pow n) a).obj _ at fee
    rw [← mapped] at fee
    exact fee ((Obj.map_eq_zero h row).not.mpr nz)
  · intro f hf
    change (1:Obj K S).Res (Obj.map f row)
    rw [eq,Obj.map_map]
    obtain ⟨o,ho⟩ := hf
    exact pure_const _ _ ⟨o,funext fun j => congrFun ho (s j)⟩

end FiniteStock.Direct
end
