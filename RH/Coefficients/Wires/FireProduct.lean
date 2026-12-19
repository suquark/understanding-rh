module
public import RH.Coefficients.Bose.Products
public import RH.Coefficients.Wires.FireGrid
public import RH.Coefficients.Grading.SectorFamilyProduct
public import RH.Coefficients.Sectors.Split
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]
variable {L' : Type} (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (t : ℝ)
attribute [local implicit_reducible] empty comap model prod addRows
section
variable [Finite L] [Finite L'] [Finite X]
include hnv
lemma fire_comap (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).fire P j₀ t (BoseWeight.comap e w) = T.fire P j₀ t w := by
  rw [← hotGrid_fire, ← hotGrid_fire]
  refine P.graded_reindex hnv _ _ e (.refl _) ?_
    (View.ext (fun _ _ _ => Iff.rfl)) ?_ (fun _ => rfl)
  · refine View.ext fun s l m => ?_
    simp only [View.rel_center, View.rel_comap, Equiv.apply_eq_iff_eq]
    rfl
  · intro l d
    simp only [hotGrid, hotEntry, powers_comap]
    rfl

end

section
variable (T : Bose R L X) (U : Bose R L' Y)

private lemma hot_score_prod (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).score t (Graded.split.symm (d, e)) = T.score t d + U.score t e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, prod, Finsupp.sum_sumElim]
  rw [add_sub_add_comm, add_div]
  rfl

variable [Finite X] [Finite Y] (w : BoseWeight K L X) (v : BoseWeight K L' Y)

private lemma hot_entry_prod (l : L × L') (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).hotEntry j₀ (BoseWeight.prod w v) l (Graded.split.symm (d, e)) =
      T.hotEntry j₀ w l.1 d * U.hotEntry j₀ v l.2 e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  have hot_series_comap {A B C : Type} (f : A → B) (z : Signal R B C) (l : A) :
      plainSeries j₀ l (Signal.comap f z) = plainSeries j₀ (f l) z := rfl
  have weight_at {A B C : Type} (f : A → B) (z : BoseWeight K B C) (l : A) :
      BoseWeight.comap f z l = z (f l) := rfl
  simp only [hd, hotEntry, powers_prod, map_mul, hot_series_comap, plainSeries_rename,
    BoseWeight.prod, Pi.mul_apply, weight_at, BoseWeight.rename_apply]
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul ..

lemma hot_table_prod :
    (T.prod U).hotGrid j₀ t (BoseWeight.prod w v) =
      (T.hotGrid j₀ t w).prod (U.hotGrid j₀ t v) := by
  refine Graded.ext rfl (funext ?_) (funext ?_) ?_ (funext fun l => funext fun d => ?_)
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · apply AddMonoidHom.ext
    intro d
    obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simp [Graded.prod, hotGrid, hot_score_prod]
  · obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simp only [hotGrid, Graded.prod, hot_entry_prod, AddEquiv.apply_symm_apply]

include hnv in
lemma fire_prod [Finite L] [Finite L'] :
    (T.prod U).fire P j₀ t (BoseWeight.prod w v) = T.fire P j₀ t w + U.fire P j₀ t v := by
  rw [← hotGrid_fire, ← hotGrid_fire, ← hotGrid_fire, hot_table_prod]
  exact P.graded_prod hnv ..

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
