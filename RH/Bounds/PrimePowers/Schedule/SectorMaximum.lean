module
public import RH.Bounds.PrimePowers.Balance.SectorTap
public import RH.Coefficients.Phase.PhaseMaximum
public import RH.Coefficients.Score.Division
public import RH.Coefficients.Phase.PhaseSplit

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable {K : Type} [Field K] {p : ℕ} {D : LocalData R K p} {t : ℝ}

namespace Comparison
variable {J : Comparison G D t L}
    {X Y : Type} {T : Bose R L X} {U : Bose R L Y} {e : X → Y}
    {w v : BoseWeight K L X} {a b : ℝ}

open LocalData
variable [CharZero K] {A B : ℝ → ℝ} {x y z η : Signal R L X} {f g : PL} {n : ℕ} {q : Bool}

open Pressure.Exchange.SimpleMask

lemma Rated.sup (lo : WeightLower J.hot t) (hi : WeightFree J.cold t) {f₀ g₀ : ℝ → ℝ}
    (hf : J.Rated q T n x f f₀) (hg : J.Rated q T n x g g₀)
    {s rows : Rows} (hs : s.Holds f) (htest : rows.Holds g) :
    J.Rated q T n x (f ⊔ g) (jointFee s rows f₀ g₀) := by
  classical
  intro Y _ U e he η δ hη
  obtain ⟨h0,hδ,ok,k,ht,hgap⟩ := hη
  obtain ⟨M, idx, hM, hh⟩ := split_rows s rows hs htest hδ hgap
  refine cancel_free (U:=U) lo hi ok ht (fun P => (hM P).trans_lt (sub_lt_self _ (by positivity))) ?_
  let y := M.share Sum.inr (Signal.rename Sum.inl η)
  have hy0 (c) : (y c).Vanishes := by
    cases c with
    | none => exact (h0.rename _).sub (.sum (fun _ _ => .var _))
    | some a => exact .var _
  have hsplit : Signal.rename Sum.inl η = ∑ c, y c := (M.sum_share _ _).symm
  have hU := split_into (U:=U) M ok
  rw [D.rename_atom q (h0.mul_left _), map_mul, Signal.rename_rename, hsplit,
    Finset.mul_sum, D.atom_sum q (fun c _ => (hy0 c).mul_left _)]
  let cost : s.I ⊕ rows.I → ℝ := Sum.elim (fun _ => f₀ (δ/2)) (fun _ => g₀ (δ/2))
  have total : jointFee s rows f₀ g₀ δ = ∑ c : Option M.Y, cost (idx c) := by
    rw [Equiv.sum_comp idx cost, Fintype.sum_sum_type]
    simp [jointFee, cost]
  rw [total]
  refine Prepaid.base (Prepaid.prod fun c _ => ?_)
  have offer : J.Demand (split (U:=U) M ok) q n
      (Sum.elim (fun _ => f) (fun _ => g) (idx c)) (y c) (δ/2) :=
      ⟨hy0 c,half_pos hδ,split_ok (U:=U) M ok c,_,split_clause (U:=U) M ok c, hh c⟩
  rcases hx : idx c with i|i <;> rw [hx] at offer
  · exact hf.extended (he.trans hU) offer
  · exact hg.extended (he.trans hU) offer

lemma Rated.read (lo : WeightLower J.hot t) (hi : WeightFree J.cold t) [Fact p.Prime] (hot : Insert D t J.P J.hot) (cold : Insert D t J.H J.cold)
    (hx : T.Read x f) :
    J.Rated q T n x f 0 := by
  induction hx with
  | tap h => exact .tap hot cold h
  | add _ _ ix iy =>
    have fee := ix.add iy
    have fee_eq : (fun d => (0 : ℝ → ℝ) d + (0 : ℝ → ℝ) d) = 0 := by funext d; simp
    rw [fee_eq] at fee
    exact fee
  | @sup _ f g _ _ if₁ if₂ =>
    obtain ⟨s,hs⟩ := tests f
    obtain ⟨rows,ht⟩ := tests g
    have eq : jointFee s rows 0 0 = 0 := by funext d; simp [jointFee]
    rw [← eq]
    exact if₁.sup lo hi if₂ hs ht
  | mono _ h i => exact i.mono h

end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
