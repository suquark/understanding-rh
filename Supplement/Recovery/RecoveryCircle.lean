import RH.Analysis.Poles.NearestEstimate
import RH.Analysis.Poles.PrimeContinuation
import RH.Analysis.Poles.PrimePoleBound

/-! After removal of the pole from squares, work in Re s > 1/3.
RH is an explicit hypothesis in this supplement. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter Disk.PrimePoles Disk.PrimeRadius Metric OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Ordinary
namespace Disk.Recovery

def wall (α : ℝ) := 1 + 1/(2*α)
def outer (α : ℝ) := 1 + 2/(3*α)

structure Nearest (α : ℝ) (a : ℂ) : Prop where
  inside : ‖a‖ < outer α
  pos : 0 < a.im
  root : riemannZeta (arg α a) = 0
  least : ∀ z, ‖z‖ < outer α → riemannZeta (arg α z) = 0 → ‖a‖ ≤ ‖z‖

variable {α : ℝ} {a z : ℂ}

theorem inside (ha : 0 < α) (hz : ‖z‖ < outer α) : 1/3 < (arg α z).re := by
  unfold outer at hz
  have h := (lt_div_iff₀ (show 0 < 3*α by positivity)).mp
    (show z.re-1 < 2/(3*α) by linarith [Complex.re_le_norm z])
  simp only [arg,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  linarith only [h]

lemma zeta_line (rh : RiemannHypothesis) (hz : 0 < z.re) (h : riemannZeta z = 0) :
    z.re = 1/2 := by
  apply rh z h _ (by rintro rfl; exact riemannZeta_one_ne_zero h)
  rintro ⟨n,rfl⟩
  simp at hz
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem coord (rh : RiemannHypothesis) (ha : 0 < α)
    (hz : ‖z‖ < outer α) (h : riemannZeta (arg α z) = 0) : z.re = wall α := by
  have e := zeta_line rh (by linarith only [inside ha hz] : 0 < (arg α z).re) h
  simp only [arg,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at e
  rw [wall,← sub_eq_iff_eq_add',eq_div_iff (by positivity : 2*α ≠ 0)]
  linarith only [e]

lemma outer_le (ha : 0 < α) : outer α ≤ 1 + 1/α := by
  unfold outer
  apply add_le_add_right
  field_simp
  norm_num

theorem finite_points (ha : 0 < α) :
    ∃ S : Finset ℂ, ∀ z, z ∈ S ↔ ‖z‖ < outer α ∧ riemannZeta (arg α z) = 0 := by
  classical
  obtain ⟨Z,hZ⟩ := bounded_zeros (2*α+4)
  refine ⟨(Z.image (point α)).filter (fun z => ‖z‖ < outer α),fun z => ?_⟩
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h,hz⟩
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    unfold arg
    rw [restore ha]
    exact ⟨hz,((hZ w).mp hw).2⟩
  · rintro ⟨hz,h⟩
    exact ⟨Finset.mem_image.mpr ⟨arg α z,(hZ _).mpr ⟨disk_bound ha (by linarith)
      (hz.le.trans (outer_le ha)),h⟩,recover ha z⟩,hz⟩

lemma conj_root (hz : riemannZeta (arg α z) = 0) :
    riemannZeta (arg α (conj z)) = 0 := by
  rw [show arg α (conj z) = conj (arg α z) by simp [arg],riemannZeta_conj,hz,map_zero]

theorem nearest (ha : 0 < α)
    (hex : ∃ z, ‖z‖ < outer α ∧ riemannZeta (arg α z) = 0) : ∃ a, Nearest α a := by
  obtain ⟨z,h⟩ := hex
  obtain ⟨S,mem⟩ := finite_points ha
  obtain ⟨b,hb,lo⟩ := S.exists_min_image (fun w => ‖w‖) ⟨_,(mem z).mpr h⟩
  obtain ⟨hz,hb'⟩ := (mem b).mp hb
  have im := (inside_zero ha (hz.trans_le (outer_le ha)) hb').2
  have least w hw h := lo w ((mem w).mpr ⟨hw,h⟩)
  rcases im.lt_or_gt with hn|hp
  · exact ⟨conj b,by simpa using hz,by simpa using hn,conj_root hb',by simpa using least⟩
  exact ⟨b,hz,hp,hb',least⟩

theorem Nearest.gap (h : Nearest α a) (rh : RiemannHypothesis) (ha : 0 < α) :
    ∃ R : ℝ, ‖a‖ < R ∧ R < outer α ∧
      ∀ z, ‖z‖ ≤ R → riemannZeta (arg α z) = 0 → z = a ∨ z = conj a := by
  classical
  obtain ⟨S,mem⟩ := finite_points ha
  obtain ⟨R,lo,hi,gap⟩ := radius_gap S (fun x => ‖x‖) h.inside
  refine ⟨R,lo,hi,fun z hz h0 => ?_⟩
  have hd := hz.trans_lt hi
  exact equal_pair ((gap z ((mem z).mpr ⟨hd,h0⟩) hz).antisymm (h.least z hd h0))
    ((coord rh ha hd h0).trans (coord rh ha h.inside h.root).symm)

end Disk.Recovery
end
