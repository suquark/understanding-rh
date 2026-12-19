import RH.IntegerTest.FiniteCriterion

/-! Keep the station fixed. The analytic rounding lemma allows 1/(2m)
above log q + b/m. Take exactly r=2b in the upper bound. -/
namespace ResidueGrowth.Grid
open Ordinary Real ExactPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

def once (u v : ℕ) : Bool :=
  finiteAt u v (2 * base (100000+u) (v+1) - 1)

theorem value_at_cut {b : ℕ} (hb : 0 < b) (q m : ℕ) :
    (cap q b m (2*b-1)).val =
      log q + ((2:ℝ)*b+1) * log (1+1/(2*(m:ℝ))) := by
  have step : ((2*b-1:ℕ):ℝ) + 1 = 2 * (b:ℝ) := by
    exact_mod_cast (show 2*b-1 + 1 = 2*b by omega)
  have he : (b:ℝ)/m/(2*b) = 1/(2*(m:ℝ)) := by
    by_cases hm : m = 0
    · simp [hm]
    · field_simp
  rw [cap,Amount.val_add,floorPrice_eq,increment_eq,step,he]
  ring

theorem outward {b m : ℕ} (hb : 0 < b) (hm : b ≤ m) (q : ℕ) :
    limitAt q b m ≤ (cap q b m (2*b-1)).val ∧
    (cap q b m (2*b-1)).val ≤ limitAt q b m + 1/(2*(m:ℝ)) := by
  have hp : 0 < m := hb.trans_le hm
  refine ⟨(bracket q b m _ hp hm).2.1,?_⟩
  have up := log_le_sub_one_of_pos (show 0 < (1:ℝ) + 1/(2*(m:ℝ)) by positivity)
  rw [add_sub_cancel_left] at up
  rw [value_at_cut hb,limitAt]
  calc
    _ ≤ log q + (2*(b:ℝ)+1) * (1/(2*(m:ℝ))) := by gcongr
    _ = _ := by field_simp; ring

theorem at_size (all : ∀ u v, once u v = true)
    {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) :
    cutoff j A (2 * base j A - 1) = true := by
  have h := all (j-100000) (A-1)
  rwa [once,finiteAt,Nat.add_sub_of_le hj,Nat.sub_add_cancel ha] at h

/-- No accuracy index or search for small slack is present here. -/
theorem pure (all : ∀ u v, once u v = true)
    {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A)
    {H : Band} (test : DilationGrid.Test (base j A) ((base j A)^j) A H) :
    let b := base j A
    let m := b^j
    PureCheck A b m q H dLog (cap q b m (2*b-1)).val := by
  intro b m L I left right
  obtain ⟨i,mem,hh,hi,_⟩ := every (by decide : 1 < q)
    (show b = q ^ start j A from rfl) test (show coded q b m L I from ⟨left,right⟩)
  have h := at_size all hj ha
  rw [cutoff] at h
  obtain ⟨site,fee⟩ := (of_decide_eq_true h) i mem
  rw [Amount.le_iff,amount,quote_ok _ _ hi] at fee
  refine ⟨_,(stationsFor_ok _ _ _ _ hh _).mp site,?_⟩
  exact fee
end ResidueGrowth.Grid
