module
public import RH.Coefficients.FiniteCuts.Clock.Band

/-! Comparing the two computations without a limit algebra.
The induction on Clock.Run follows RH/Clock/Geometry/Compare. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Planar
open Tables Clock
variable {R L X J : Type} [CommRing R] [Fintype L] [Encodable L] [Encodable J]
    {E : Tables.Run R L X J} {C : Type} [Fintype C]
open Clock.Geometry
variable {p : Params} {c : Clock.Geometry.Frame p} {g : Grid c}
open scoped Matrix.Module
local instance [DecidableEq C] : Module (Matrix C C (Module.End R (Form R L))) (C → Form R L) :=
  Matrix.Module.matrixModule (ι:=C) (R:=Module.End R (Form R L)) (M:=Form R L)

variable (D : FanMaps E g.fan.cover)

def held (E : Tables.Run R L X J) (g : Grid c) (i : g.Bin) (x : Form R L) : Prop :=
  inside E E.m x (safe g i)

private lemma split_blind {y : Form R L} {ys : g.Bin → Form R L}
    (hs : IsSplit (held E g) y ys) (i : g.Bin) :
    D.proj i y - ys i ∈ state E g i 0 E.m := by
  rw [full le_rfl]
  change _ ∈ within E E.m {P | ¬ c.Target 0 P}
  have off {a b : g.Bin} (hne : b ≠ a) :
      D.proj a (ys b) ∈ within E E.m {P | ¬ c.Target 0 P} := by
    apply (D.respect a (hs.held b)).mono
    intro P hp ht
    exact hne (direct_unique ht hp.1 hp.2)
  rw [← D.sum_proj (ys i), ← hs.sum_eq, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases h : j = i
  · rw [h, sub_self]
    exact Submodule.zero_mem _
  exact Submodule.sub_mem _ (off h) (off (Ne.symm h))

private lemma letter_blind {x v u : Form R L} {ys : g.Bin → Form R L}
    (hs : IsSplit (held E g) (u * x) ys)
    (hu : inside E E.m u {Q | c.Letter Q})
    {n : ℕ} (hn : n < 2 * p.k) {src : g.Bin} (hx : v - x ∈ state E g src n E.m) (i : g.Bin) :
    D.proj i (u * v) - ys i ∈ state E g i (n + 1) E.m := by
  rw [← sub_add_sub_cancel (D.proj i (u * v)) (D.proj i (u * x)), ← map_sub, ← mul_sub]
  exact Submodule.add_mem _ (ordinary D hu i src n E.m hn (v - x) hx)
    (state_mono (Nat.zero_le _) le_rfl (split_blind D hs i))

private lemma run_blind {Λ : Type} {u : Λ → Form R L} (hu : ∀ l, inside E E.m (u l) {Q | c.Letter Q})
    {e : Expr g.Bin Λ} {x y : g.Bin → Form R L} (run : Clock.Run (held E g) u e x y)
    {v : g.Bin → Form R L} {n : ℕ} (hn : n + e.deg (fun _ ↦ 1) ≤ 2 * p.k)
    (hx : ∀ i, v i - x i ∈ state E g i n E.m) (i : g.Bin) :
    (e.eval (fun l ↦ D.mat (u l)) • v) i - y i ∈ state E g i (n + e.deg (fun _ ↦ 1)) E.m := by
  induction run generalizing n v i with
  | diag z keep x =>
    rw [Expr.eval, Expr.deg, add_zero, Matrix.Module.smul_apply,
      Fintype.sum_eq_single i, Matrix.diagonal_apply_eq]
    · dsimp only
      by_cases h : keep i = true
      · rw [ite_eq_left h, ite_eq_left h, Int.cast_smul_eq_zsmul, ← smul_sub]
        exact zsmul_mem (hx i) _
      · rw [ite_eq_right h, ite_eq_right h, zero_smul, zero_smul, sub_self]
        exact Submodule.zero_mem _
    · intro j h
      rw [Matrix.diagonal_apply_ne _ (Ne.symm h), zero_smul]
  | @block dst src l x ys hs =>
    rw [Expr.eval, Expr.deg, Matrix.Module.single_smul, ← Pi.sub_apply, ← Pi.single_sub,
      Pi.single_apply]
    split
    · subst i
      exact letter_blind D hs (hu l) hn (hx src) _
    · exact Submodule.zero_mem _
  | add _ _ ihF ihG =>
    rw [Expr.deg] at hn
    rw [Expr.eval, Expr.deg, add_smul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact Submodule.add_mem _
      (state_mono (Nat.add_le_add_left (le_max_left _ _) n) le_rfl (ihF (by omega) hx i))
      (state_mono (Nat.add_le_add_left (le_max_right _ _) n) le_rfl (ihG (by omega) hx i))
  | @mul F G _ _ _ _ _ ihF ihG =>
    rw [Expr.eval, mul_smul]
    rw [Expr.deg, add_comm (F.deg _) (G.deg _), ← add_assoc] at hn ⊢
    exact ihF hn (ihG (by omega) hx) i


include D in
theorem trace (he : E.m = p.m) (w : BandLines E p)
    {u : Letter p.B → Form R L} {γ : R} (hγ : IsUnit γ)
    (h : Package E c γ u) {y : Form R L} (hy : inside E E.m y {P | c.Anchor P})
    {f : Expr g.Bin (Letter p.B)} (hf : IsCorrection p g.time f)
    {r : Form R L} (ht : Trace (held E g) u y f g.ends r) :
    inside E E.m (γ ^ p.d • (u .bit * y) - r) (ending c)ᶜ ∧
      inside E E.m r (outside c)ᶜ := by
  obtain ⟨x, z, hs, run, rfl⟩ := ht
  let Z := γ ^ p.d • (u .bit * y)
  constructor
  · change Z - (∑ i ∈ g.ends, z i) ∈ within E E.m _
    rw [← D.sum_proj Z, ← Finset.univ_inter g.ends, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ g.ends
    · let v := (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i
      rw [ite_eq_left hi, ← sub_add_sub_cancel _ v]
      refine Submodule.add_mem _ (correction D he w hf hγ h hy i) ?_
      have hn : 0 + f.deg (fun _ ↦ 1) ≤ 2 * p.k := by rw [zero_add]; exact hf.deg
      have herr : v - z i ∈ state E g i (2 * p.k) E.m :=
        state_mono hn le_rfl (run_blind D h.held run hn (split_blind D hs) i)
      exact ((full le_rfl).mp herr).mono fun _ hp hep => hp (endpoint_target hep)
    · rw [ite_eq_right hi, sub_zero]
      apply (D.respect i (((h.held .bit).carry hy).smul (γ ^ p.d))).mono
      intro P hp hep
      exact hi (g.end_of_cover hp.2 hep.2)
  · have hz : ∀ i, held E g i (z i) :=
      run.held hs.held
        (fun i ↦ (within E E.m (safe g i)).zero_mem)
        (fun i _ _ ↦ (within E E.m (safe g i)).add_mem)
        (fun i n _ ↦ (within E E.m (safe g i)).smul_of_tower_mem n)
    change (∑ i ∈ g.ends, z i) ∈ within E E.m _
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    exact inside.mono (hz i) fun _ hp hr => direct_out hr hi hp


end Planar
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
