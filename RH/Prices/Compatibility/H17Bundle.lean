module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Compatibility.H17Cost

/-! A single target over all translates. Each translated integer array
is used n times, each long wire k times. An exchange of digits will turn
the sum of long deficits into n copies of the sum of short deficits. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Words
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter
open Setting Real
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {E : Type} [Fintype E] (l : E → Plane × Plane)
    (a : Lot K) {n : ℕ} (w : E → Fin n) (e : E)
    {d : Desk K} {Z : Kit K}

def localGap (u : d.PageData Z) :=
  recorded u.H (fun v => u.P v ∘ Desk.translate (shift l w)) (segment K (l e)) 1

lemma forward (d : Desk K) (Z : Kit K) :
    Under (d.requests Z) (short l w e d Z) (fun u => localGap l w e u) := by
  apply ((Lot.edge K (l e).1 (l e).2).to_view (shift l w) d Z).amend
  intro u
  rw [Lot.gap_view]
  simp only [Lot.view,Lot.edge_mass,Lot.edge_obj,Prod.mk.eta,localGap,recorded,
    Nat.cast_one,Nat.cast_ofNat,log_one,add_zero,short]
  exact le_of_eq (by ring)

lemma backwards (d : Desk K) (Z : Kit K) :
    Under (d.requests Z) (fun u => localGap l w e u) (short l w e d Z) := by
  apply ((Lot.edge K (l e).1 (l e).2).from_view (shift l w) d Z).amend
  intro u
  rw [Lot.gap_view]
  simp only [Lot.view,Lot.edge_mass,Lot.edge_obj,Prod.mk.eta,localGap,recorded,
    Nat.cast_one,Nat.cast_ofNat,log_one,add_zero,short]
  exact le_of_eq (by ring)

def combined (k : ℕ) (u : d.PageData Z) :=
  a.view (shift l w) u + k * ∑ j, localGap l w j u

def batch (l : E → Plane × Plane) (a : Lot K) (n k : ℕ)
    (i : (Fin n × (E → Fin n)) ⊕ (Fin k × E × (E → Fin n))) : Lot K :=
  match i with
  | .inl (_,v) => a.moved (shift l v)
  | .inr (_,j,v) => Lot.edge K (start l v j) (stop l v j)

lemma total (d : Desk K) (Z : Kit K) (n k : ℕ) (hn : 0 < n) :
    Under (d.requests Z) (fun u => ∑ i, (batch l a n k i).pay u)
      (fun u => n * (∑ w : E → Fin n, combined l a w k u) +
        k * (Fintype.card E:ℝ) * (Fintype.card (E → Fin n):ℝ) * (log 2)) := by
  have left := (Under.total _ _ (fun w : E → Fin n => a.to_view (shift l w) d Z)).mul
    (Nat.cast_nonneg n)
  have edges (j : E) := (many l j d Z n hn).trans
    ((Under.total _ _ (fun w : E → Fin n => forward l w j d Z)).mul (Nat.cast_nonneg n))
  have right := (Under.total _ _ edges).mul (Nat.cast_nonneg k)
  apply (left.add right).amend
  intro u
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,batch,Lot.gap_eq,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,nsmul_eq_mul,combined,← Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun w j => localGap l w j u)]
  exact le_of_eq (by ring)

lemma collect (n k : ℕ) (hn : 0 < n) {B S : Finset Plane}
    (inc : ∀ w : E → Fin n, ∀ i ∈ B, i + shift l w ∈ S)
    (sites : a.L.supp ⊆ B) (old : ∀ e, (l e).1 ∈ B ∧ (l e).2 ∈ B) :
    ∃ t : Lot K, t.L.supp ⊆ S ∧ ∀ (d : Desk K) (Z : Kit K),
    Under (d.requests Z) (fun u => t.pay u)
      (fun u => n * (∑ w : E → Fin n, combined l a w k u) +
        k * (Fintype.card E:ℝ) * (Fintype.card (E → Fin n):ℝ) * (log 2)) := by
  have cover (i) (_ : i ∈ Finset.univ) : (batch l a n k i).L.supp ⊆ S := by
    rcases i with ⟨_,v⟩ | ⟨_,j,v⟩
    · exact a.moved_cover _ (fun i hi => inc v i (sites hi))
    obtain ⟨x,y⟩ := ends l v j inc (old j) hn
    exact Lot.edge_cover K x y
  obtain ⟨t,sub,all⟩ := Lot.gather Finset.univ (batch l a n k) S cover
  exact ⟨t,sub,fun d Z => (all d Z).trans (total l a d Z n k hn)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Words
end
