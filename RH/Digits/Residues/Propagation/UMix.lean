-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Digits.Residues.Propagation.URates
import RH.Bounds.Cold.PairedConvex
import RH.Coefficients.Wires.FireGrid
import all RH.Coefficients.Sectors.Placement
import RH.Coefficients.Weights.FireScalar
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}
open Bose
variable {J} {X α : Type} [Finite X] [Finite α]
    {T : Bose (ZMod q) E X}
    {d : ℝ} {b c : Ω → ℝ}

lemma from_grid {a : Graded (ZMod q) E X α} :
    (J.toFamily.graded a + value G (-d)) ≤ showRows G (fun _ : Unit => b) ↔
      ∀ i : a.LiveTest, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in G,
      J.toFamily.grade a i z ≤ b z + d + ε := by
  rw [Family.graded,add_value,le_rows]
  constructor
  · intro f i ε he
    obtain ⟨s,a⟩ := f i ε he
    filter_upwards [a] with z v
    obtain ⟨_,_,g⟩ := v
    linarith only [g]
  · intro f i ε he
    refine ⟨{()},?_⟩
    filter_upwards [f i ε he] with z hi
    exact ⟨(),Finset.mem_singleton_self _,by linarith only [hi]⟩

attribute [local implicit_reducible] Bose.place

/-- At a fixed degree the coefficient array is independent of the placements.
Only the row legs and the tap legs move. -/
theorem mix_views {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
    {d₁ d₂ : ℝ} (hd : d = u*d₁ + v*d₂)
    (hr : ∀ i, u • r₁ i + v • r₂ i = T.row i)
    (ha : ∀ i, u • a₁ i + v • a₂ i = T.loc i)
    (h₁ : ((meter J t E).run (T.place r₁ a₁) + value G (-d₁)) ≤
      showRows G (fun _ : Unit => b))
    (h₂ : ((meter J t E).run (T.place r₂ a₂) + value G (-d₂)) ≤
      showRows G (fun _ : Unit => c)) :
    ((meter J t E).run T + value G (-d)) ≤
      showRows G (fun _ : Unit => fun z => u * b z + v * c z) := by
  let ρ := RingHom.id (ZMod q)
  let S₁ := T.place r₁ a₁
  let S₂ := T.place r₂ a₂
  change (S₁.fire J.toFamily ρ t + value G (-d₁)) ≤ _ at h₁
  change (S₂.fire J.toFamily ρ t + value G (-d₂)) ≤ _ at h₂
  change (T.fire J.toFamily ρ t + value G (-d)) ≤ _
  rw [← grid_fire,from_grid] at h₁ h₂ ⊢
  let A := S₁.grid ρ t
  let B := S₂.grid ρ t
  let C := T.grid ρ t
  rintro ⟨⟨n,k⟩,hn,live⟩ ε he
  change 0 < n at hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  let R := fun i => (A.row i, B.row i)
  let L := fun i => (A.tap i, B.tap i)
  let W := T.label.center.map (fun p => (p,p))
  have h₁' : W.map Prod.fst = T.label.center := by
    unfold W
    rw [View.map_map]
    exact View.map_id _
  have h₂' : W.map Prod.snd = T.label.center := by
    unfold W
    rw [View.map_map]
    exact View.map_id _
  have hm : W.map (u • Prod.fst + v • Prod.snd) = T.label.center := by
    unfold W
    simp only [View.map_map,Function.comp_def,Pi.add_apply,Pi.smul_apply,← add_smul,hs,one_smul]
    exact View.map_id _
  let V := Graded.placed W R L n k
  have left : V.map Prod.fst = A.sectorView n k :=
    Graded.placed_map W R L n k A Prod.fst h₁' (fun _ => rfl) (fun _ => rfl)
  have right : V.map Prod.snd = B.sectorView n k :=
    Graded.placed_map W R L n k B Prod.snd h₂' (fun _ => rfl) (fun _ => rfl)
  have mid : V.map (u • Prod.fst + v • Prod.snd) = C.sectorView n k :=
    Graded.placed_map W R L n k C _ hm
      (fun i => congrArg Pair.site (hr i)) (fun i => congrArg Pair.site (ha i))
  have motion := J.see_mix V Prod.fst Prod.snd (C.sector n k) hu hv hs
  rw [left,right,mid] at motion
  have comb {I : Type} (e : I →₀ ℕ) (f g l : I → Pair)
      (eq : ∀ i, u • f i + v • g i = l i) :
      e.sum (fun i m => (m : ℝ) * (l i).b) =
        u * e.sum (fun i m => (m : ℝ) * (f i).b) +
        v * e.sum (fun i m => (m : ℝ) * (g i).b) := by
    rw [Finsupp.mul_sum, Finsupp.mul_sum, ← Finsupp.sum_add]
    congr 1
    funext i m
    rw [← eq i, Pair.add_b, Pair.smul_b, Pair.smul_b, smul_eq_mul, smul_eq_mul]
    ring
  have sc : C.score k = u * A.score k + v * B.score k := by
    simp only [A,B,C,S₁,S₂,grid,score,AddMonoidHom.coe_mk,ZeroHom.coe_mk,place]
    rw [comb k.1 _ _ _ hr, comb k.2 _ _ _ ha]
    ring
  let ia : A.LiveTest := ⟨⟨n,k⟩,hn,live⟩
  let ib : B.LiveTest := ⟨⟨n,k⟩,hn,live⟩
  let ic : C.LiveTest := ⟨⟨n,k⟩,hn,live⟩
  filter_upwards [motion,h₁ ia ε he,h₂ ib ε he] with z g ac bc
  have mix : J.toFamily.grade C ic z ≤
      u * J.toFamily.grade A ia z + v * J.toFamily.grade B ib z := by
    change (J.toFamily.see (C.sectorView n k) (C.sector n k) z + C.score k) / n ≤
      u * ((J.toFamily.see (A.sectorView n k) (C.sector n k) z + A.score k) / n) +
      v * ((J.toFamily.see (B.sectorView n k) (C.sector n k) z + B.score k) / n)
    rw [sc,← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [g]) hp.le
  refine mix.trans ((add_le_add (mul_le_mul_of_nonneg_left ac hu)
    (mul_le_mul_of_nonneg_left bc hv)).trans_eq ?_)
  rw [hd]
  linear_combination ε * hs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
