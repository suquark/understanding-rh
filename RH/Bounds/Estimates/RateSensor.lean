module
public import RH.Prices.Places.Slopes.PlainArm

/-! For the ordinary sensor, a row and a head have identical signed
intercepts. The only other input is the sum of the negative fees. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels
open Certified Certified.Watch Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice.Offset NumberField SectorSchema SectorSchema.LinearRow
namespace ExactPrice.Temperatures

open ExactPrice.FiniteSlopes

variable {I : Type} {tent : I → Tent} (ids : Labels I)
    (a : ∀ i, Slopes (tent i)) (o : ∀ i, BranchOrder (tent i)) (H : I → Height)

theorem correction_ok [Fintype I] (hH : ∀ i, (H i).Matches (tent i))
    {k : ℕ} (hk : 0 < k) (extra : Bool) :
    Reads (adjust ids (fun i => armOf (a i) (o i) (H i)) k extra) (-(∑ i, (mask (tent i) extra).dummy k)) := by
  let := ids.eq
  have eq : (Finset.univ : Finset I) = ids.all.dedup.toFinset := by
    ext i; simp [ids.cover i]
  rw [eq,List.sum_toFinset _ (List.nodup_dedup _)]
  let c (i : I) := payment (H i) k (rise (a i) (o i) - (a i).row)
    (rise (a i) (o i) - 1/100) extra
  have u (i : I) : Reads (c i) ((mask (tent i) extra).dummy k) :=
    payment_ok (hH i) (a i) (o i) (t:=k) (by exact_mod_cast hk) extra
  have r := (reads_sum ids.all.dedup u).mul (-1)
  rw [Rat.cast_neg,Rat.cast_one,neg_one_mul] at r
  exact r

variable {L : Type} {T : Sensors (𝓞 ℚ) L}

def moves (a : Roster T) (H : T.I → Height) : Intercepts (Rows T) (Taps T) :=
  (ExactPrice.FiniteSlopes.project a H).shifts

theorem moves_ok (a : Roster T) (H : T.I → Height)
    (hH : ∀ i, (H i).Matches (T.tent i)) (V : View Plane L) :
    prices T V (moves a H) := by
  intro k hk d u
  rcases u with _ | ((e|⟨i,y⟩)|(e|⟨i,r|⟨y,b⟩⟩))
  · exact correction_ok a.order.sensor a.slopes (headOrder a) H hH hk false d
  · exact Empty.elim e
  · exact (hH i).loss_ok k d
  · exact Empty.elim e
  · exact (hH i).income_ok k r d
  · exact ((hH i).side.false b).elim

end ExactPrice.Temperatures
end
