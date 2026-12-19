module
public import RH.Bounds.PrimePowers.Schedule.SectorMaximum
public import RH.Coefficients.Phase.Separate
public import RH.Coefficients.Phase.Paired
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel
variable {Ω : Type*} {G : Filter Ω} {R K L X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {D : LocalData R K p} {t : ℝ} {P H : AbsoluteValue K ℝ}

open Score
namespace Comparison
variable {J : Comparison G D t L} [Finite X]
local notation "u" => Signal.var (Sum.inr false)
local notation "v" => Signal.var (Sum.inr true)
local notation "ι" => Signal.rename Sum.inl

/-- The two added rows share the cost of the paired exponential.
    The new tap reads only u, so it has the same cost as u. -/
def cross (J : Comparison G D t L) (T : J.Space X) (a : ℕ) (A J₀ B : Pair) : J.Space (X ⊕ Bool) where
  T := T.T.paired A J₀ B
  ρ := Sum.elim T.ρ (fun i => cond i (D.owe a) (a*D.beta))
  γ := Sum.elim T.γ (fun _ => a*D.beta)
  valid := by
    rintro (i | i)
    · exact (T.valid i).rename J.scalar.ultra (fun _ => rfl)
    · exact payable.var _ rfl

theorem cross_eq (J : Comparison G D t L) (T : J.Space X) (a : ℕ) (A J₀ B : Pair) (r : ℝ) :
    (J.cross T a A J₀ B).atScale r =
      (T.atScale r).paired (Score.shift (r * (a*D.beta)) A)
        (Score.shift (r * (a*D.beta)) J₀) (Score.shift (r * D.owe a) B) := by
  unfold Weighted.atScale cross tilt Bose.paired Bose.addTap Bose.addTaps Bose.addRows
  congr 1
  · funext i
    rcases i with i | (_|_) <;> rfl
  · funext i
    cases i <;> rfl

theorem cross_into (J : Comparison G D t L) (T : J.Space X) (a : ℕ) (A J₀ B : Pair) :
    T.Into (J.cross T a A J₀ B) Sum.inl := by
  refine ⟨fun i => rfl,fun r => ?_⟩
  rw [cross_eq]
  apply PairedTranslation.embeds

variable {U : J.Space X} {a b : ℕ} {c δ : ℝ} {A J₀ B : Pair} {η : Signal R L X}

theorem cross_v (hm : 0 < δ) (hb : a * D.beta + δ ≤ c + B.b) (s : B.site = 0) :
    J.Demand (J.cross U a A J₀ B) false a (.const c) v δ := by
  refine Demand.mk_const (d:=B.b) (.var _) (payable.var _ rfl) (fun r => ?_) hm hb
  rw [cross_eq,LocalData.balance_false]
  have h := Bose.Taps.row (T:=(U.atScale r).paired (Score.shift (r * (a*D.beta)) A)
      (Score.shift (r * (a*D.beta)) J₀) (Score.shift (r * D.owe a) B)) (.inr true)
  exact s ▸ h

theorem cross_u {d : ℝ} (hm : 0 < δ) (hb : b * D.beta + δ ≤ c + (d + J₀.b)) (s : J₀.site = 0)
    (hη : η.Vanishes) (hw : payable D J.P t U.ρ (D.owe (a+b)) η)
    (ht : ∀ r, (U.atScale r).Taps η ⟨0,d+r*D.owe (a+b)⟩) :
    J.Demand (J.cross U a A J₀ B) false b (.const c) (ι η * u) δ := by
  have eq : D.owe b = D.owe (a+b) + a*D.beta := by
    rw [LocalData.owe,LocalData.owe,Nat.cast_add]; ring
  refine Demand.mk_const (d:=d+J₀.b) (hη.rename _ |>.mul_right _)
    ?_ (fun r => ?_) hm hb
  · rw [LocalData.balance_false,eq]
    exact ((J.cross_into U a A J₀ B).pay J.scalar.ultra hw).mul J.scalar.ultra (payable.var _ rfl)
  · rw [cross_eq,LocalData.balance_false,eq]
    let S := (U.atScale r).paired (Score.shift (r * (a*D.beta)) A)
      (Score.shift (r * (a*D.beta)) J₀) (Score.shift (r * D.owe a) B)
    have h : S.Taps u ⟨0, J₀.b + r*(a*D.beta)⟩ := by
      rw [←s]
      exact Bose.Taps.tap (T:=S) (Sum.inr ())
    have e := (J.cross_into U a A J₀ B).go r
    rw [cross_eq] at e
    rw [mul_add,add_add_add_comm]
    exact (e.taps (ht r)).mul h

theorem cross_paid [Fact p.Prime] [CharZero K] :
    J.Paid (J.cross U a A J₀ B) (D.atom false (-u * v)) 0 := by
  refine (J.atom_paid (q:=false) (U:=J.cross U a A J₀ B) (x:=-u*v) (.mul_left (.var _) _)
    (a:=a*D.beta+D.owe a) ?_ ?_).free
  · exact payable.mul (a:=a*D.beta) (b:=D.owe a) J.scalar.ultra
      (payable.neg (payable.var _ rfl)) (payable.var _ rfl)
  · rw [LocalData.balance_false,LocalData.owe_zero,LocalData.owe]
    exact le_of_eq (by ring)

end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
