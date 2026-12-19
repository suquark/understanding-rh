import RH.Primes.Grid.GrowthTables

/-! For fixed integers the input set is a product of a finite set of
high interval lists and all bounded shifts of the low mesh. Each pair
determines a station and an exactly comparable growth value. -/
namespace ResidueGrowth.Grid
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Restart ExactBands DilationGrid Finset

abbrev Input (b m t : ℕ) := Table × (Fin (width b m) → Fin (2*t))

def inputs (A b m t : ℕ) : Finset (Input b m t) :=
  highs b m A ×ˢ Finset.univ

variable {b m t : ℕ} (A q : ℕ) (e : Input b m t)

def result :=
  station A q b m e.1 (rows q m e.2).2

def amount :=
  quote b m (rows q m e.2).2 (result A q e)

def Good (b m t : ℕ) : Prop :=
  ∀ i ∈ inputs A b m t, result A q i ∈ stationsFor A q b m i.1 ∧
    (amount A q i).val < limitAt q b m

variable {A q J : ℕ} {e : Input b m t}

theorem valid (hq : 1 < q) (hJ : 100000 ≤ J) (hA : 0 < A)
    (hb : b = q^t) (hm : m = b^J) (cut : Round.roundCut q J A ≤ b)
    (mem : e ∈ inputs A b m t) :
    ∃ H L I, Test b m A H ∧ coded q b m L I ∧
      Prints e.1 H ∧ Prints (rows q m e.2).2 I ∧ Prints (rows q m e.2).1 L := by
  obtain ⟨H,test,hd⟩ := high_sound (by rw [hb]; positivity) hA (mem_product.mp mem).1
  obtain ⟨L,I,ok,left,right⟩ := rows_ok hq hJ hb hm cut e.2
  exact ⟨H,L,I,test,ok,hd,right,left⟩

theorem every (hq : 1 < q) (hb : b = q^t) {H L I : Band}
    (test : Test b m A H) (ok : coded q b m L I) :
    ∃ i ∈ inputs A b m t,
      Prints i.1 H ∧ Prints (rows q m i.2).2 I ∧ Prints (rows q m i.2).1 L := by
  obtain ⟨d,mem,hd⟩ := high_complete test
  obtain ⟨s,left,right⟩ := rows_complete hq hb ok.2
  exact ⟨(d,s),mem_product.mpr ⟨mem,mem_univ _⟩,hd,right,left⟩

theorem recover (h : Good A q b m t) (hq : 1 < q) (hb : b = q^t)
    {H L I : Band} (test : Test b m A H) (ok : coded q b m L I) :
    ∃ s ∈ stations A q b m H, growth I (Xval b m) s ≤ limitAt q b m := by
  obtain ⟨i,mem,hi,hd,_⟩ := every hq hb test ok
  obtain ⟨site,fee⟩ := h i mem
  refine ⟨_,(stationsFor_ok _ _ _ _ hi _).mp site,?_⟩
  rw [amount,quote_ok _ _ hd] at fee
  exact fee.le

end ResidueGrowth.Grid
