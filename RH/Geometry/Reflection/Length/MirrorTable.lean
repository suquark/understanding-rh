module
public import RH.Geometry.Reflection.Length.MirrorAlphabet
public import RH.Geometry.Reflection.Pages.Cross

/-! Number every word and every permutation. Each nonzero entry records one word copied to all input sites, its permutation at the reveal site and the same permutation at every control site. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

open DigitLabels Reflection.Mirror
namespace Print
variable (q : ℕ) [Fact q.Prime] (n : ℕ)
    (K S : Finset Grid)

def reveal : Grid := ![-1,1]

def letters : CopySet (Fin n → ZMod q) :=
  ⟨(inc K).n,fun i => ((inc K).enum i).elim reveal Subtype.val,words q n⟩
def orders (n : ℕ) (S : Finset Grid) : CopySet (Equiv.Perm (Fin n)) :=
  ⟨(orderedSites S).n,fun i => (orderedSites S).enum i,perms n⟩

def table :=
  gridProduct (letters q n K).table (orders n S).table

def x (j : Fin (table q n K S).n) : Option K → Fin n → ZMod q :=
  let w := letters q n K
  w.permute (inc K).enum (pairIndex w.table (orders n S).table j).1
def y (j : Fin (table q n K S).n) : S → Equiv.Perm (Fin n) :=
  let o := orders n S
  o.permute (orderedSites S).enum (pairIndex (letters q n K).table o.table j).2

def firstControl (S : Finset Grid) (h : S.Nonempty) : ↥S :=
  (orderedSites S).enum ⟨0,Finset.card_pos.mpr h⟩

/-- Read the first control site in the order already used for this
table. Only its permutation can give a nonzero summand. -/
def entries (h : S.Nonempty) (j : Fin (table q n K S).n) : ZMod q :=
  let π := y q n K S j (firstControl S h)
  (if ∀ i : K, x q n K S j none ∘ π = x q n K S j (some i) then 1 else 0) *
    (if ∀ i : S, y q n K S j i = π then 1 else 0)

/-- The all-zero words and the identity permutations give an entry 1. -/
theorem live (h : S.Nonempty) : entries q n K S h ≠ 0 := by
  let r := pairIndex (letters q n K).table (orders n S).table
  let f := (letters q n K).permute (inc K).enum
  let g := (orders n S).permute (orderedSites S).enum
  let j := r.symm (f.symm 0, g.symm (fun _ => Equiv.refl _))
  have hx : x q n K S j = 0 := by
    change f (r j).1 = 0
    rw [show r j = _ from r.apply_symm_apply _]
    exact f.apply_symm_apply _
  have hy : y q n K S j = fun _ => Equiv.refl _ := by
    change g (r j).2 = _
    rw [show r j = _ from r.apply_symm_apply _]
    exact g.apply_symm_apply _
  have one : entries q n K S h j = 1 := by simp [entries,hx,hy]
  exact fun eq => one_ne_zero (one.symm.trans (congrFun eq j))

def written (h : S.Nonempty) : PrimeTable q :=
  column _ _ (live q n K S h)

noncomputable section
open scoped Classical

def realize (K : Finset Grid) : K ≃ RationalRead.sites K :=
  Equiv.ofBijective (fun x => ⟨Survey.site x.val,Finset.mem_image_of_mem _ x.prop⟩)
    ⟨fun a b e => Subtype.ext (ExactSites.injective (congrArg Subtype.val e)),
    fun z => by
      obtain ⟨a,h,t⟩ := Finset.mem_image.mp z.prop
      exact ⟨⟨a,h⟩,Subtype.ext t⟩⟩

def start (K : Finset Grid) :=
  (inc K).enum.trans (Equiv.optionCongr (realize K))
def finish (S : Finset Grid) :=
  (orderedSites S).enum.trans (realize S)

lemma start_index (i : Fin (letters q n K).r) :
    Survey.site ((letters q n K).sites i) =
      ((start K) i).elim revealSite Subtype.val := by
  change Survey.site (((inc K).enum i).elim reveal Subtype.val) =
    ((Equiv.optionCongr (realize K)) ((inc K).enum i)).elim revealSite Subtype.val
  cases (inc K).enum i with
  | none =>
    change ExactSites.point ![-1,1] = !₂[-1,1]
    simp
  | some a => rfl

lemma end_index (i : Fin (orders n S).r) :
    Survey.site ((orders n S).sites i) =
      ((finish S) i).val := rfl

def convert :=
  let w := letters q n K
  let o := orders n S
  (pairIndex w.table o.table).trans
    ((w.permute (start K)).prodCongr (o.permute (finish S)))

lemma convert_letters (j : Fin (table q n K S).n) (a : Option K) :
    (convert q n K S j).1 ((Equiv.optionCongr (realize K)) a) = x q n K S j a := by
  obtain ⟨i,rfl⟩ := (inc K).enum.surjective a
  let w := letters q n K
  let r := (pairIndex w.table (orders n S).table j).1
  exact (w.decode_ok (start K) r i).trans (w.decode_ok (inc K).enum r i).symm

lemma convert_orders (j : Fin (table q n K S).n) (a : S) :
    (convert q n K S j).2 (realize S a) = y q n K S j a := by
  obtain ⟨i,rfl⟩ := (orderedSites S).enum.surjective a
  let o := orders n S
  let r := (pairIndex (letters q n K).table o.table j).2
  exact (o.decode_ok (finish S) r i).trans (o.decode_ok (orderedSites S).enum r i).symm

end
end Print

end ExactPrice.Residue.Room.Length
end
