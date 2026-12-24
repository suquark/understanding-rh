import Supplement.Sector.TicketPlacement
import Supplement.Sector.ObsViews

/- The geometric column at the centre uses the same labels as all positive
   powers. The total score uses every power and row degree exactly once. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Observation
open Certified Certified.Watch OneTarget ExactPrice
namespace TicketInput

section Center
variable {L : Type} [Fintype L] [Encodable L] {K : Subfield ℂ}

def central (P : Placed L) : RawCode :=
  (P.both (Placed.single 0 id)).code fun _ => 1

theorem central_ok {P : Placed L} {V : View Plane L} (w : ℚ ≃+* K) (h : P.Names V) :
    RationalRead.seen w (central P) = (centerRaw K V).obj := by
  have h0 : Survey.site 0 = 0 := by
    ext i
    change ((0:ℚ):ℝ) = 0
    norm_num
  have name := h.both (Placed.names_single h0 id)
  exact Placed.code_ok (V:=V.center) (e:=Equiv.refl L) name w
    (fun _ => 1) 1 (by intro x; simp)

end Center

section Degrees
variable {I J : Type} [Fintype I] [Encodable I] [Finite J]

def indices (I : Type) [Fintype I] [Encodable I] : List I :=
  List.ofFn (Encodable.fintypeEquivFin (α:=I)).symm

theorem listed (i : I) : i ∈ indices I :=
  List.mem_ofFn.mpr ((Encodable.fintypeEquivFin (α:=I)).symm.surjective i)

def total (g : I → Amount) :=
  ((indices I).map g).foldr Amount.add Amount.zero

theorem total_ok (g : I → Amount) : (total g).val = ∑ i, (g i).val := by
  have h (l : List Amount) :
      (l.foldr Amount.add Amount.zero).val = (l.map Amount.val).sum := by
    induction l with
    | nil => simp
    | cons z l ih => simp [ih]
  rw [total,h,indices,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  exact Equiv.sum_comp (Encodable.fintypeEquivFin (α:=I)).symm (fun i => (g i).val)

def price (R : Profile I) (a d : I → ℕ) :=
  total fun i => ((R.tapCost i).scale (a i)).add ((R.rowCost i).scale (d i))

theorem price_ok {X : Type} [Finite X] (R : Profile I)
    (er : I ≃ X) (et : I ≃ J) (k : ℝ) (row : X → Pair) (loc : J → Pair)
    (h : R.Names k (row ∘ er) (loc ∘ et)) (D : Graded.Deg X J) :
    (price R (D.2 ∘ et) (D.1 ∘ er)).val =
    (D.2.sum (fun i n => (n : ℝ) * (loc i).b) -
      D.1.sum (fun i n => (n : ℝ) * (row i).b)) / k := by
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite X
  rw [price,total_ok,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    ← Equiv.sum_comp et (fun i => (D.2 i : ℝ) * (loc i).b),
    ← Equiv.sum_comp er (fun i => (D.1 i : ℝ) * (row i).b),
    ← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Amount.val_add,Amount.val_scale,Amount.val_scale,(h i).2.2.1,(h i).2.2.2]
  simp only [Function.comp_apply,Rat.cast_natCast]
  ring

end Degrees
end TicketInput
