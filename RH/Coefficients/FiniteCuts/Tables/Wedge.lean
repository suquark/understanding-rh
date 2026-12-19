module
public import RH.Coefficients.FiniteCuts.Splitting.Simultaneous

/-! The smaller target used in the low-sensor part of the RH argument.
Outside the prescribed cone the coordinate is set to zero, which belongs
to none of the positive intervals to be certified. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

def wedge : Set Plane := {z | 1.9*z 0 ≤ z 1 ∧ z 1 ≤ 3.1*z 0}
def coord (z : Plane) : ℝ := if z ∈ wedge then z 0 else 0

def axisAt (i : Fin 2) : Plane →ₗ[ℝ] ℝ :=
  innerₗ Plane (EuclideanSpace.single i 1)

theorem atAxis (i : Fin 2) (z : Plane) : axisAt i z = z i := by
  change ⟪EuclideanSpace.single i (1 : ℝ),z⟫ = _
  fin_cases i <;>
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]

theorem poly_wedge : Poly (fun z : Plane => z ∈ wedge) := by
  apply ((Poly.atom ((1.9:ℝ) • axisAt 0 - axisAt 1,0)).both
    (Poly.atom (axisAt 1 - (3.1:ℝ) • axisAt 0,0))).change
  intro z
  change (1.9 * axisAt 0 z - axisAt 1 z + 0 ≤ 0 ∧
    axisAt 1 z - 3.1 * axisAt 0 z + 0 ≤ 0) ↔ _
  simp only [atAxis,add_zero,sub_nonpos]
  rfl

variable {R L X : Type} [CommRing R] {T : Catalogue R L X}
    {p a : ℕ} {A : LimitSet} {f : L → R}

theorem Stable.inWedge (h : Stable T p a f A) {l r : ℝ} (hl : 0 < l) (hr : l ≤ r)
    (ok : ∀ t ∈ Icc l r, ∀ z ∈ A t, z 0 = t → z ∈ wedge → False) :
    Secured T p a f coord (Icc l r) := by
  obtain ⟨m,c⟩ := h
  let m' : Model (fun t => A t ∩ wedge) :=
    ⟨_,m.poly.both (poly_wedge.pull pointMap),fun t => by rw [← m.exactAt t]; rfl⟩
  have no : clearOf (fun t => A t ∩ wedge) (Icc l r) (axisAt 0) := by
    rintro t ht z hz ⟨ha,hw⟩
    rw [atAxis] at hz
    exact ok t ht z ha hz hw
  obtain ⟨d,hd,u⟩ := uniform m' (intervals l r) no
  let e := min d l / 2
  have he : 0 < e := half_pos (lt_min hd hl)
  have lim : e < min d l := half_lt_self (lt_min hd hl)
  refine ⟨e/4,by linarith,fun v => Can.grid hr he ?_⟩
  intro t ht
  apply (c v (e,t) he (hl.trans_le ht.1)).map
  intro Y U i hc
  apply On.mono hc
  intro z hz hn
  change |coord z - t| ≤ e at hz
  by_cases hw : z ∈ wedge
  · rw [coord,ite_eq_left hw] at hz
    apply u e he.le (lim.trans_le (min_le_left _ _)) t ht z _ ⟨hn,hw⟩
    rwa [atAxis]
  · rw [coord,ite_eq_right hw] at hz
    linarith only [lim.trans_le (min_le_right _ _),ht.1,(abs_le.mp hz).1]


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
