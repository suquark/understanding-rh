module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Fractions.ForceRows
public import RH.Prices.Joint.Bridge
public import RH.Prices.Joint.Upper

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable [Fintype I] {A : Rows K I} {x y p q : I} {t : ℝ}

open Certified.Kit.LocalSheet.Dynamic (fee_between ofSheet wire_money)

/-- Apply joint convexity directly to the two ends of a bit.
The moving rows can have different prices for that bit. -/
theorem Rows.joint (A : Rows K I) (a b c x y z : I)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (h : A.sees (fun d => Between d a b c t))
    (j : A.sees (fun d => Between d x y z t)) (ε : ℝ) (he : 0 < ε) :
    A.sees (fun d => d c z ≤ (1-t)*d a x+t*d b y+ε) := by
  let l : Bool → I := fun e => if e then x else a
  let r : Bool → I := fun e => if e then y else b
  let m : Bool → I := fun e => if e then z else c
  have bound := (ofSheet A.laws A.cap).upper ht l r m
    (by
      intro i
      cases i
      · exact h.mono fun _ e => fee_between e
      · exact j.mono fun _ e => fee_between e)
    Finset.univ (by simp)
    (Layout.wire false true (Fin 2)) (wire (Fin 2) K)
    (Certified.Kit.LocalSheet.Dynamic.Quotation.wire_ne K _) he
  filter_upwards [bound] with w hw
  rw [wire_money,wire_money,wire_money] at hw
  exact hw

theorem Sharp.joint (s : Sharp A) {a b c x y z : I} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h : A.sees (fun d => Between d a b c t)) (j : A.sees (fun d => Between d x y z t)) :
    A.sees (fun d => d c z ≤ (1-t)*d a x+t*d b y) :=
  s.le (fun d => d c z) (fun d => (1-t)*d a x+t*d b y) (A.joint a b c x y z ht h j)

theorem same (s : Sharp A) (ht : t ∈ Set.Icc 0 1)
    (hp : A.sees fun d => Between d x y p t)
    (hq : A.sees fun d => Between d x y q t) :
    A.sees (fun d => d p q = 0) := by
  filter_upwards [s.joint ht hp hq,A.meaning] with w m metric
  rw [metric.self,metric.self,mul_zero,mul_zero,add_zero] at m
  exact le_antisymm m (Rows.dNonneg metric p q)

end InsertRows
end
