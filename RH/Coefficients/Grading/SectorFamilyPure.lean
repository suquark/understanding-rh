module
public import RH.Coefficients.Grading.SectorFamilyPower
public import RH.Coefficients.Sectors.Defs
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

variable (hv : IsNonarchimedean v)
variable {Y : Type} [Finite Y]

lemma pure_bound {M : Layout Plane Y} {g : Y → K} (hg : M.Pure g)
    {c : ℝ} (h : ∀ y, g y ≠ 0 → Real.log (v (g y)) ≤ c) :
    ∀ᶠ u in G, read (r.val u) M g ≤ ↑c := by
  by_cases hh : g = 0
  · simp [hh]
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hh
  let := Fintype.ofFinite Y
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image _ (fun x => v (g x)) ⟨z,Finset.mem_univ z⟩
  have hpos : 0 < v (g y) := (v.pos hz).trans_le (hy z (Finset.mem_univ z))
  have ne := v.eq_zero.not.mp hpos.ne'
  let A := Layout.subsingle Plane Unit
  let w := (fun _ : Unit => g y)
  have hw : w ≠ 0 := Function.ne_iff.mpr ⟨(),ne⟩
  have bound : ∀ᶠ u in G, read (r.val u) M g ≤ read (r.val u) A w := by
    refine r.laws.contract (((M.pure_const (g y)⁻¹).mul hg).pull (A.local_snd M)) ?_ ?_
    · intro i
      simp only [map_mul,map_inv₀]
      exact (inv_mul_le_iff₀ hpos).mpr (by simpa using hy i.2 (Finset.mem_univ _))
    intro i
    simpa only [Fintype.sum_unique,w] using (mul_inv_cancel_left₀ ne (g i)).symm
  filter_upwards [bound,r.laws.scalar _ ne] with u hu eq
  rw [read_of A hw] at hu
  exact hu.trans (WithBot.coe_le_coe.mpr (eq.le.trans (h _ ne)))

include hv in
lemma add_column (V : View Plane L) (M : Layout Plane Y) (T : L × Y → K)
    (g : Y → K) (hg : M.Pure g)
    {c : ℝ} (h : ∀ y, g y ≠ 0 → Real.log (v (g y)) ≤ c) :
    ∀ᶠ u in G, r.view (V.prod M.view) (fun x => T x * g x.2) u ≤
      r.view (V.prod M.view) T u + ↑c := by
  let A : L × (Y × Y) → K := fun x => T (x.1,x.2.1) * g x.2.2
  have first := r.view_pull hv V A (fun x => T x * g x.2)
    (M.local_id.prod M.local_id) (fun _ _ => rfl)
  have second : ∀ᶠ u in G, r.view (V.prod (M.prod M).view) A u =
      r.view ((V.prod M.view).prod M.view) (tmul T g) u := by
    refine r.view_equiv hv (Equiv.prodAssoc L Y Y).symm ?_ (fun _ => rfl)
    ext s x y
    simp [and_assoc]
  have left := r.realize hv M id (V:=M.view) (by simp) g
  filter_upwards [first,second,r.view_prod hv (V.prod M.view) M.view T g,
    left,r.pure_bound hg h] with u f s p a b
  rw [s,p,a,View.push_id] at f
  exact f.trans (add_le_add_right b _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
