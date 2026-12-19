module
public import RH.Bounds.Pullback.PullNumber
public import RH.Digits.Recovery.Low.LowPoints
public import RH.Geometry.Width.WidthBounds
import RH.Digits.Comparison.Charge
import RH.Geometry.Width.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The low-copy cost is a sum of increases of width. For each term
we compute the new and old widths with the origin included. The
common precision pays for both subtractions and the factor log q. -/
@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open ExactSites OneTarget.Survey RationalWidth Real
namespace ExactPrice.Pullback
namespace Copies

variable {N : ℕ} (q : ℕ)
def estimate (s : Finset Coord) (k : ℕ) : ℚ := (enclose (insert 0 s) k).1

def delta (s : Finset Coord) (v : ℚ) (k : ℕ) : ℚ :=
  estimate (insert (v • ![1,0]) s) k - estimate s k

def fine (q N d : ℕ) := 2*N*q*(d+1)

def total (s : Fin N → Finset Coord) (v : Fin N → ℚ) (d : ℕ) : Amount :=
  (Amount.ofNat q).scale (∑ i, delta (s i) (v i) (fine q N d))

open scoped Classical in
lemma between (s : Finset Coord) (k : ℕ) :
    |(estimate s k : ℝ) - (Cell.hull (s.image point)).width| ≤ 1 / ((k:ℝ)+1) := by
  obtain ⟨a,b,h⟩ := enclose_spec (insert 0 s) k
  change (↑(enclose _ _).1:ℝ) ≤ Flat.width ((insert 0 s).image point) at a
  change Flat.width ((insert 0 s).image point) ≤ _ at b
  have gap : ((enclose (insert 0 s) k).2:ℝ) - ((enclose (insert 0 s) k).1:ℝ) <
      1 / ((k:ℝ)+1) := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_natCast]
      using (Rat.cast_lt (K:=ℝ)).mpr h
  rw [Finset.image_insert,point_zero] at a b
  rw [Cell.width_hull,estimate,abs_of_nonpos (sub_nonpos.mpr a)]
  linarith only [gap,b]

variable {Q : DigitPrime ℚ} {I E : Type} {L : Primes.Band} {a : I → Low Q E}
  (p : LowPoints L a)

open scoped Classical in
lemma each (i : I) (k : ℕ) :
    |(delta (p.points i) (p.speed i) k:ℝ) * log Q.q - (a i).charge| ≤
      (1 / ((k:ℝ)+1) + 1 / ((k:ℝ)+1)) * Q.q := by
  let u := p.speed i • ![(1:ℚ),0]
  have hu : point u = (a i).dest := by
    rw [show point u = _ from point_smul (p.speed i) ![1,0],p.height,point_pair]
    norm_num [Low.dest,axis]
  have right := between (insert u (p.points i)) k
  have left := between (p.points i) k
  rw [Finset.image_insert,hu,Cell.hull_insert,← p.hull i,sup_comm] at right
  rw [← p.hull i] at left
  rw [Low.charge_eq,mul_comm (log _),← sub_mul,abs_mul,abs_of_nonneg (log_natCast_nonneg _),
    delta,Rat.cast_sub,sub_sub_sub_comm]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add right left))
    (log_le_self (Nat.cast_nonneg _)) (log_natCast_nonneg _) (by positivity)

lemma budget (N d : ℕ) :
    let k := fine q N d
    (N:ℝ) * ((1 / ((k:ℝ)+1) + 1 / ((k:ℝ)+1)) * q) ≤ 1 / ((d:ℝ)+1) := by
  intro k
  rw [← add_div,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [k,fine,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  linarith

lemma total_gap [Fintype I] (d : ℕ) :
    |(total Q.q (p.points ∘ p.order.enum) (p.speed ∘ p.order.enum) d).val -
      charge a| ≤ 1 / ((d:ℝ)+1) := by
  let k := fine Q.q p.order.n d
  have e : (∑ i : Fin p.order.n, (a (p.order.enum i)).charge) = charge a :=
    Equiv.sum_comp p.order.enum (fun j => (a j).charge)
  rw [total,Amount.val_scale,Amount.val_nat,Rat.cast_sum,Finset.sum_mul,← e,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => each p (p.order.enum i) k)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact budget Q.q _ _

def entry (s : Fin N → Finset Coord) (v : Fin N → ℚ) (n : ℕ) : Estimate :=
  let logq := Estimate.fixed ((Amount.ofNat q).scale n)
  let loss := Estimate.rational ((n:ℚ)/128)
  (Estimate.add ⟨total q s v⟩ logq).sub loss

lemma entry_ok [Fintype I] (n : ℕ) :
    (entry Q.q (p.points ∘ p.order.enum) (p.speed ∘ p.order.enum) n).Gets
      (charge a + n * log Q.q - (n:ℝ)/128) := by
  have g : (⟨total Q.q (p.points ∘ p.order.enum) (p.speed ∘ p.order.enum)⟩ : Estimate).Gets
      (charge a) := total_gap p
  simpa [entry] using (g.add (Estimate.gets_fixed ((Amount.ofNat Q.q).scale n))).sub
    (Estimate.gets_rational ((n:ℚ)/128))

end Copies

end ExactPrice.Pullback
end
