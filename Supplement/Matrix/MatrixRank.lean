module
public import Supplement.Matrix.MatrixSlope
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The large-parameter limit is an assertion about phi alone. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
open Real Finset Filter Topology
open scoped Classical
variable {I : Type} [Fintype I] {p : ℕ} [hp : Fact p.Prime]

def reduce (p : ℕ) (A : Matrix I I ℤ) := A.map (Int.castRingHom (ZMod p))

theorem rank_of_form [DecidableEq I] (A : Matrix I I ℤ) (s : I → ℕ) (hs : ∀ i, s i ≠ 0)
    (U V U' V' : Matrix I I ℤ) (f : U*A*V = form s) (g : U'*form s*V' = A) :
    (reduce p A).rank = (univ.filter (fun i => padicValNat p (s i) = 0)).card := by
  let k : Matrix I I ℤ →+* Matrix I I (ZMod p) := (Int.castRingHom _).mapMatrix
  have ff := congrArg k f
  have gg := congrArg k g
  rw [map_mul,map_mul] at ff gg
  have eq : (k A).rank = (k (form s)).rank := by
    apply Nat.le_antisymm
    · rw [←gg]
      exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)
    · rw [←ff]
      exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)
  have lifted : k (form s) = Matrix.diagonal (fun i => (s i : ZMod p)) := by
    change (form s).map (Int.castRingHom _) = _
    ext i j
    simp [form,Matrix.diagonal_apply]
  change (k A).rank = _
  rw [eq,lifted,Matrix.rank_diagonal,Fintype.card_subtype]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,ne_eq,ZMod.natCast_eq_zero_iff,
    dvd_iff_padicValNat_ne_zero (hs i),not_not]

theorem rank_limit [DecidableEq I] [Nonempty I] (A : Matrix I I ℤ)
    (s : I → ℕ) (hs : ∀ i, s i ≠ 0)
    (U V U' V' : Matrix I I ℤ) (f : U*A*V = form s) (g : U'*form s*V' = A)
    {D : ℝ} (hd : 0 < D) :
    Tendsto (fun t => exp (phi p s t D / D)) atTop (𝓝 ((reduce p A).rank:ℝ)) := by
  let term (i : I) (t : ℝ) := exp (-(t * log p * padicValNat p (s i)) / D)
  have single (i : I) (_ : i ∈ univ) :
      Tendsto (term i) atTop (𝓝 (if padicValNat p (s i) = 0 then 1 else 0)) := by
    by_cases e : padicValNat p (s i) = 0
    · simp [term,e]
    rw [ite_eq_right e]
    have hlog : 0 < log p := log_pos (by exact_mod_cast hp.out.one_lt)
    have hn : (-(log p * padicValNat p (s i)) / D : ℝ) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hlog (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)))) hd
    have aux := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hn).mpr tendsto_id)
    exact aux.congr (fun t => by
      dsimp [term]
      congr 1
      ring)
  have eq (t : ℝ) : exp (phi p s t D / D) = ∑ i, term i t := by
    rw [phi,formula,mul_div_cancel_left₀ _ hd.ne',exp_log]
    exact sum_pos (fun _ _ => exp_pos _) univ_nonempty
  rw [show (fun t => exp (phi p s t D / D)) = _ from funext eq,
    rank_of_form A s hs U V U' V' f g]
  simpa using tendsto_finsetSum univ single

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
end
