module
public import RH.Bounds.Pullback.PullCode

/-! A repeated position gives one letter made from all readings there.
Consequently every single letter appearing in the completed table is
realized by an actual input. Distinct positions remain independent. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open Offset.Columns
variable {X Y : Type} (d : Data X)
def listAt (s : Grid) := d.cols.filter fun c => decide (c.grid = s)
def letters (s : Grid) (x : X) := (listAt d s).map fun c => (c.letter x).val
def sites := (d.cols.map Column.grid).dedup
def atSite (s : Grid) := Column.output d.labels s (letters d s)
def grouped : Data X := ⟨d.labels,(sites d).map (atSite d)⟩

lemma letters_eq (s : Grid) (x y : X) :
    letters d s x = letters d s y ↔ Agree d s x y := by
  simp only [letters,List.map_inj_left,listAt,List.mem_filter,decide_eq_true_eq,and_imp,
    Agree,Fin.val_inj]

lemma grouped_eq (s : Grid) (x y : X) :
    Agree (grouped d) s x y ↔ Agree d s x y := by
  constructor
  · intro h c mem eq
    have hm : s ∈ sites d := List.mem_dedup.mpr (List.mem_map.mpr ⟨c,mem,eq⟩)
    have t := h _ (List.mem_map_of_mem (f:=atSite d) hm) rfl
    exact (letters_eq d s x y).mp ((Column.output_eq ..).mp t) c mem eq
  · intro h c mem eq
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
    change t = s at eq
    subst t
    exact (Column.output_eq ..).mpr ((letters_eq d s x y).mpr h)

lemma unique_site : Function.Injective (positionList (grouped d)) := by
  intro i j eq
  have ids : (grouped d).cols.length = (sites d).length := by simp [grouped]
  have cmp (k : Fin (grouped d).cols.length) :
      positionList (grouped d) k = (sites d).get (Fin.cast ids k) := by
    rw [positionList,List.get_eq_getElem,List.get_eq_getElem]
    simp only [grouped,List.getElem_map]
    rfl
  rw [cmp,cmp] at eq
  exact (Fin.cast_injective ids) (List.nodup_iff_injective_get.mp
    (List.nodup_dedup (d.cols.map Column.grid)) eq)

def table := code (grouped d.center)

theorem table_like (s : Grid) (x y : X) :
    (table d).like s x y ↔ (code d.center).like s x y :=
  (code_like _ _ _ _).trans ((grouped_eq _ _ _ _).trans (code_like _ _ _ _).symm)

theorem table_exact : (table d).Exact :=
  exact_at_origin _ (fun e => origin d ((table_like d 0 _ _).mp e))

theorem table_pull (ys : Labels Y) (f : Y → X) :
    (table d).Copies (table (pull d ys f)) f := by
  intro s hn x y eq
  exact (table_like _ _ _ _).mpr (pull_copies d ys f _ hn x y ((table_like _ _ _ _).mp eq))

theorem table_join (e : Data X) :
    ((table d).pair (table e)).Copies
      (table (join d e)) (fun x => (x,x)) := by
  intro s hn x y eq
  rw [Array.pair_like,table_like,table_like] at eq
  exact (table_like _ _ _ _).mpr
    (join_copies d e _ hn x y ((Array.pair_like _ _ _ _ _).mpr eq))

end ExactPrice.Pullback
end
