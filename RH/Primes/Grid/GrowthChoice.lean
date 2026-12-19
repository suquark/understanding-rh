import Mathlib.Data.List.MinMax
import RH.Primes.Grid.GrowthAt

/-! Visit the rational stations in increasing order. Keep the earlier
station at an exact tie. The final comparison uses integer arithmetic. -/
namespace ResidueGrowth.Grid
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Restart ExactPrice Finset DilationGrid

def stationsFor (A q b m : ℕ) (D : Table) : Finset ℚ :=
  (net A q b m).filter fun x => ∃ i ∈ D, i.1 ≤ x ∧ x ≤ i.2

theorem stationsFor_ok (A q b m : ℕ) {D : Table} {H : Band} (h : Prints D H) (x : ℚ) :
    x ∈ stationsFor A q b m D ↔ (x:ℝ) ∈ stations A q b m H := by
  rw [stationsFor,mem_filter,stations,Set.mem_inter_iff,H.mem_carrier,h]
  constructor
  · rintro ⟨a,i,hi,l,r⟩
    refine ⟨⟨_,mem_image_of_mem liftPair hi,?_⟩,x,a,rfl⟩
    exact ⟨Rat.cast_le.mpr l,Rat.cast_le.mpr r⟩
  · rintro ⟨⟨y,hy,l,r⟩,u,hu,e⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have ex : x = u := Rat.cast_injective e
    exact ⟨ex.symm ▸ hu,i,hi,Rat.cast_le.mp l,Rat.cast_le.mp r⟩

open Tally

/-- Every candidate uses the same denominator B. We compare the integers
M(B) themselves, in increasing order of the dilation. -/
def station (A q b m : ℕ) (H I : Table) : ℚ :=
  let Z := stationsFor A q b m H
  let P := Z.biUnion (primesAt b m I)
  let B := radical P ^ 2
  ((Z.sort (· ≤ ·)).argmin fun s => amount (primesAt b m I s) B).getD 0

theorem station_ok {A q b m : ℕ} {DH DI : Table} {H I : Band}
    (hh : Prints DH H) (hi : Prints DI I) {s : ℝ} (hs : s ∈ stations A q b m H) :
    let x := station A q b m DH DI
    (x:ℝ) ∈ stations A q b m H ∧ growth I (Xval b m) x ≤ growth I (Xval b m) s := by
  obtain ⟨hx,x,h,rfl⟩ := hs
  have h' := (stationsFor_ok A q b m hh x).mpr ⟨hx,x,h,rfl⟩
  let Z := stationsFor A q b m DH
  let P := Z.biUnion (primesAt b m DI)
  let B := radical P ^ 2
  let M := fun r => amount (primesAt b m DI r) B
  let zs := Z.sort (· ≤ ·)
  have mem : x ∈ zs := by simpa [zs,Z] using h'
  have eq (r : ℚ) (hr : r ∈ zs) :
      growth I (Xval b m) r = Real.log (M r) / (B:ℝ) := by
    have sub : primesAt b m DI r ⊆ P :=
      subset_biUnion_of_mem (primesAt b m DI) (by simpa [zs] using hr : r ∈ Z)
    change _ = Real.log (amount _ (radical P ^ 2)) / _
    rw [price_ok sub,primesAt_ok b m hi]
    rfl
  rw [show station A q b m DH DI = (zs.argmin M).getD 0 from rfl]
  cases e : zs.argmin M with
  | none => exact absurd mem (by simp [List.argmin_eq_none.mp e])
  | some r =>
    simp only [Option.getD_some]
    have hm : r ∈ zs.argmin M := e
    have hr := List.argmin_mem hm
    refine ⟨(stationsFor_ok _ _ _ _ hh _).mp (by simpa [zs,Z] using hr),?_⟩
    rw [eq r hr,eq x mem]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast amount_pos _ _)
        (by exact_mod_cast List.le_of_mem_argmin mem hm)) (by positivity)

end ResidueGrowth.Grid
