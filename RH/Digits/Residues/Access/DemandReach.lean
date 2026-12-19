module
public import RH.Digits.Residues.Access.DemandMaskFrob
public import RH.Bounds.Reading.MaskReach
public import RH.Coefficients.Weights.FireRadius
public import RH.Geometry.Width.Axis
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor
open Graded Panel Bose Activation.Extraction
open scoped Classical
variable {R L α : Type} [CommRing R] [Finite α] [Finite L] [Nonempty L]
    {Ω : Type*} {G : Filter Ω} {q : ℕ} [Fact q.Prime]
    (P : Family G (trivAV (ZMod q)) (id : Plane → Plane))
    (ρ : R →+* ZMod q) {t : ℝ}
    {M : α → Mask} {x : α → L → R}

omit [Nonempty L] in lemma plain_mask (V : View Plane L) :
    P.bose ρ t (V.maskBose M x) 1 =
      P.bose (RingHom.id (ZMod q)) t (V.maskBose M (fun i => ρ ∘ x i)) 1 := by
  refine congrArg (fun Z : Bose (ZMod q) L _ => P.graded (Z.graded t 1)) ?_
  rw [View.map_maskBose, View.map_maskBose]
  rfl

theorem reached {v : ℝ} {y : L → ZMod q}
    (h : Reach q v M (fun i => ρ ∘ x i) y) (hv : 0 < v)
    {B : ℝ} (hb : 0 < B) (cap : ∀ i : α, ∀ p : Plane, (M i).profile p ≤ B)
    (hM : ∀ i, (M i).profile 0 < 0) (V : View Plane L) (ht : 0 < t) :
    P.bose ρ t ((V ⊔ View.copy (v • axis) y).maskBose M x) 1 ≤
      P.bose ρ t (V.maskBose M x) 1 + value G (B / t) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have qp := zero_lt_one.trans hq
  let good (s : ℝ) := ∃ i, ρ ∘ x i = y ∧ ∀ p : Plane, p 0 = s → v * p 0 ≤ (M i).profile p
  have bound : ∀ s, good s → v * s ≤ B := by
    rintro s ⟨i, _, he⟩
    exact (he !₂[s,0] rfl).trans (cap i _)
  have : Nonempty {i // ρ ∘ x i = y} := by
    obtain ⟨_, _, i, hi, _⟩ := h.exists
    exact ⟨⟨i, hi⟩⟩
  let f (i : {i // ρ ∘ x i = y}) := (M i).profile
  have cover : FrobCover q (finSup f : PL) (v • axis) (B / q) := by
    intro p hp
    rw [real_inner_smul_left,axis_inner] at hp
    obtain ⟨n,i,hi,hg⟩ := dilation_cut hq hv hb bound h hp
    refine ⟨n, ?_⟩
    rw [real_inner_smul_left,axis_inner]
    refine (hg _ ?_).trans (le_finSup f ⟨i,hi⟩ _)
    simp [div_eq_inv_mul]

  rw [plain_mask,plain_mask (V:=V)]
  let φ := RingHom.id (ZMod q)
  have hφ : ∀ a, trivAV (ZMod q) (φ a) ≤ 1 := fun _ => trivAV_le_one _
  have hnv := trivAV_ultra (ZMod q)
  have paid : TapPaid P φ t L := by
    intro X _ T a z g hz h0
    exact Bose.fire_tap P φ hnv hφ ht T 1 a hz h0
  simpa only [div_mul_cancel₀ _ qp.ne'] using
    P.mask_frob hnv φ hφ ht (V:=V) (x:=fun j => ρ ∘ x j) hM
      (fun i : {i // ρ ∘ x i = y} => i.val) (fun i => i.property) (div_pos hb qp) cover paid

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
