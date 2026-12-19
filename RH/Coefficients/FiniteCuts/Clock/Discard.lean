module
public import RH.Coefficients.FiniteCuts.Clock.Grades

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

lemma anchor {y : Form R L} (hy : inside E E.m y {P | c.Anchor P}) (j : g.Bin) :
    D.cut y j ∈ state E g j 0 0 := by
  rw [state_iff]
  exact ⟨(D.respect j hy).mono (fun _ h _ => ⟨h.2,c.anchor_forward h.1⟩),
    inside.bottom _ _ _⟩

lemma full_discard (he : E.m = p.m) {y : Form R L} (hy : inside E E.m y {P | c.Anchor P})
    {M : Matrix g.Bin g.Bin (Module.End R (Form R L))}
    (hm : M ∈ (pot E g).grade (2*p.k) p.m) (i : g.Bin) :
    (M • D.cut y) i ∈ within E E.m (ending c)ᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have h := hm i j 0 0 (by omega) _ (anchor D hy j)
  simp only [zero_add] at h
  exact ((full he.le).mp h).mono fun _ hp hep => hp (endpoint_target hep)

lemma slow_discard {y : Form R L} (hy : inside E E.m y {P | c.Anchor P})
    {M : Matrix g.Bin g.Bin (Module.End R (Form R L))}
    (hm : M ∈ (pot E g).grade (2*p.k) 0)
    (hslow : ∀ i j, M i j ≠ 0 → g.time i - g.time j < 2 * p.k * p.a)
    (i : g.Bin) :
    (M • D.cut y) i ∈ within E E.m (ending c)ᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hz : M i j = 0
  · rw [hz, zero_smul]
    exact Submodule.zero_mem _
  by_cases hi : i ∈ g.ends
  · have hym : D.cut y j ∈ state E g j 0 E.m := by
      rw [full le_rfl]
      exact (D.respect j hy).mono fun _ hp ht =>
        (hslow i j hz).not_ge (direct_gap hp.1 ht hp.2 hi)
    have h := hm i j 0 E.m (by omega) _ hym
    simp only [zero_add,add_zero] at h
    exact ((full le_rfl).mp h).mono fun _ hr he => hr (endpoint_target he)
  · have h := hm i j 0 0 (by omega) _ (anchor D hy j)
    simp only [zero_add] at h
    apply (state_iff.mp h).1.mono
    intro P hP he
    exact hi (g.end_of_cover (hP (endpoint_target he)).1 he.2)


end Planar
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
