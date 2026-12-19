module
public import RH.Coefficients.FiniteCuts.Clock.Discard
public import RH.Digits.Corrections.Polynomial.API
public import RH.Geometry.Width.Axis

/-! The correction formula on polynomial tables. The identities are imposed on
the input polynomials, prior to any choice of masks. Adapted from Clock/Geometry/Correction. -/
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

structure Package (E : Tables.Run R L X J) (c : Clock.Geometry.Frame p) (γ : R)
    (u : Letter p.B → Form R L) : Prop where
  held (l : Letter p.B) : inside E E.m (u l) {Q | c.Letter Q}
  bit_mul : u .bit * u .bit = u .bit
  low_sub_pad (i : Fin p.B) : u (.low i) - u (.pad i) = γ • u .bit
  low_pass : ∃ j : Fin p.B, inside E 1 (u (.low j)) {Q | ¬ (p.a / 4 ≤ Q 0 ∧ Q 0 ≤ 4*p.b)}

variable {γ : R} {u : Letter p.B → Form R L}

lemma normalize (hγ : IsUnit γ) (h : Package E c γ u) :
    ∃ v : Letter p.B → Form R L, Package E c 1 v ∧
      ∀ l, u l = γ ^ l.scaled • v l := by
  obtain ⟨r,rfl⟩ := hγ
  refine ⟨fun l ↦ (↑r⁻¹ : R) ^ l.scaled • u l, ?_, ?_⟩
  · exact {
      held := fun l => (h.held l).smul _
      bit_mul := by simpa using h.bit_mul
      low_sub_pad := fun i ↦ by
        simp only [Letter.scaled, pow_one, ← smul_sub, h.low_sub_pad, pow_zero,
          one_smul,smul_smul,Units.inv_mul]
      low_pass := by
        obtain ⟨j, hj⟩ := h.low_pass
        exact ⟨j, hj.smul _⟩
    }
  · intro l
    simp [smul_smul,← mul_pow]

structure BandLines (E : Tables.Run R L X J) (p : Params) where
  lo : J
  hi : J
  left (Q : Plane) : Q ∈ (E.lines lo).lo 1 ↔ Q 0 ≤ p.a/4
  right (Q : Plane) : Q ∈ (E.lines lo).hi 1 ↔ p.a/4 ≤ Q 0
  low (Q : Plane) : Q ∈ (E.lines hi).lo 1 ↔ Q 0 ≤ 4*p.b
  high (Q : Plane) : Q ∈ (E.lines hi).hi 1 ↔ 4*p.b ≤ Q 0

private lemma apos (p : Params) : 0 < p.a := by
  have hq := p.q_lower
  have hq' : 0 < p.q := by omega
  have hB : 0 < p.B := hq'.trans_le p.B_lower
  have hm : 0 < p.m := (pow_pos hB _).trans_le p.m_lower
  unfold Params.a Params.k
  positivity

open scoped Matrix.Module
local instance [DecidableEq C] : Module (Matrix C C (Module.End R (Form R L))) (C → Form R L) :=
  Matrix.Module.matrixModule (ι:=C) (R:=Module.End R (Form R L)) (M:=Form R L)

variable (D : FanMaps E g.fan.cover)

lemma window_test (w : BandLines E p) (h : Package E c 1 u) :
    Nonempty (WindowTest g.time p.a p.b p.m (fun l ↦ D.mat (u l)) (pot E g)) := by
  obtain ⟨j, hj⟩ := h.low_pass
  let x := u (.low j)
  obtain ⟨hL,hR⟩ := (h.held (.low j)).cut w.lo
  obtain ⟨hM,hH⟩ := hR.cut w.hi
  exact ⟨{
    chunk := j
    lo := D.mat (takeLeft R L w.lo x)
    mid := D.mat (takeLeft R L w.hi (takeRight R L w.lo x))
    hi := D.mat (takeRight R L w.hi (takeRight R L w.lo x))
    commute _ _ := (Commute.all _ _).map D.mat
    mid_comm _ := (Commute.all _ _).map D.mat
    hi_comm _ := (Commute.all _ _).map D.mat
    hi_mid := (Commute.all _ _).map D.mat
    idem := by rw [← map_mul, h.bit_mul]
    low_sub_pad i := by erw [← map_sub D.mat, h.low_sub_pad, one_smul]
    split := by rw [← map_add, ← map_add, add_assoc, pieces, pieces]
    letter_mem l := ordinary D (h.held l)
    mid_mem := by
      apply middle D hM (fun _ hq => hq.1.1)
      · intro h0
        have hlow := (w.right _).mp h0.1.2
        rw [PiLp.zero_apply] at hlow
        exact (div_pos (apos p) (by norm_num)).not_ge hlow
      · apply (((hj.cut w.lo).2.cut w.hi).1).mono
        rintro P ⟨⟨hbad,ha⟩,hb⟩
        exact (hbad ⟨(w.right P).mp ha,(w.low P).mp hb⟩).elim
    lo_mask_mem := slow D hL (fun _ hq => hq.1) (fun Q hq => (w.left Q).mp hq.2)
    hi_mask_mem := fast D hH (fun _ hq => hq.1.1) (fun Q hq => (w.high Q).mp hq.2)
  }⟩

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
lemma correction (he : E.m = p.m) (w : BandLines E p)
    {f : Expr g.Bin (Letter p.B)} (hf : IsCorrection p g.time f)
    (hγ : IsUnit γ) (h : Package E c γ u)
    {y : Form R L} (hy : inside E E.m y {P | c.Anchor P}) (i : g.Bin) :
    D.cut (γ ^ p.d • (u .bit * y)) i -
      (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i ∈ within E E.m (ending c)ᶜ := by
  obtain ⟨v, hv, hu⟩ := normalize hγ h
  let T := fun l ↦ D.mat (v l)
  obtain ⟨X, hX, Y, hY, hid, hslow⟩ :=
    hf.criterion T (pot E g) (window_test D w hv).some
  have hu_mat : (fun l ↦ D.mat (u l)) = (fun l ↦ γ ^ l.scaled • T l) := by
    funext l
    rw [hu, map_smul]
  have hbit : u .bit = v .bit := by simpa using hu .bit
  rw [hu_mat, hf.homogeneous.eval_scale, smul_assoc, Pi.smul_apply,
    FanMaps.cut, map_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [hbit, ← FanMaps.cut, ← D.mat_smul_cut]
  change (T .bit • D.cut y) i - (f.eval T • D.cut y) i ∈ _
  erw [← Pi.sub_apply, ← sub_smul (T .bit) (f.eval T) (D.cut y), hid, add_smul X Y (D.cut y), Pi.add_apply]
  exact Submodule.add_mem _ (full_discard D he hy hX i) (slow_discard D hy hY hslow i)


end Planar
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
