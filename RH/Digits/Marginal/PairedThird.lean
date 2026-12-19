module
public import RH.Bounds.Lower.DemandBasic
public import RH.Bounds.Lower.DemandSingle
public import RH.Digits.Sharing.PairedTri
import RH.Digits.Residues.Propagation.UEmpty
import RH.Coefficients.Weights.FireRadius
import RH.Digits.Residues.Access.DemandTapCopy
import RH.Bounds.PrimePowers.Readout.Join
import all RH.Geometry.Reflection.Probes.ComparisonMain

/-! Recover the sum from its powers at one new site.
A single strictly negative intercept makes the added powers free. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
open PriceDescent.Window Profile Read Probes.Rows
variable {Ω : Type*} {μ : Filter Ω} {E ι : Type} [Finite ι] [Nonempty ι] [Finite E] [Nonempty E]
    {q : ℕ} [Fact q.Prime]
local notation "G" => ZMod q

private lemma read_at (p : Ice μ G) (V : View Plane E) (x : E → G) (v : Plane)
    (g : Profile) (given : (Bose.empty G V).Read (Signal.C x) g.toPL)
    (hv : ∀ P, ⟪v,P⟫ ≤ g P) :
    base p (V ⊔ View.copy v x) ≤ base p V := by
  let T := Bose.empty G V
  let φ := RingHom.id G
  have hn := trivAV_ultra G
  have hs : ∀ a, trivAV G (φ a) ≤ 1 := fun _ => trivAV_le_one _
  have eq (W : View Plane E) :
      p.toFamily.bose φ 1 (Bose.empty G W) 1 = base p W := at_empty p W one_pos
  rw [← eq, ← eq]
  refine Panel.le_eps fun ε he => ?_
  let S : Finset G := Finset.univ
  let A := ε / (S.card + 1 : ℝ)
  have ha : 0 < A := by unfold A; positivity
  let a : OAI.NumberTheory.ExtendedRiemannHypothesis.Pair := ⟨v,-A⟩
  have small : a.pl ≤ g.toPL := fun P =>
    (add_le_of_nonpos_right (neg_nonpos.mpr ha.le)).trans (hv P)
  have tap := Bose.fire_tap p.toFamily φ hn hs one_pos T 1 a given
    ((neg_neg_of_pos ha).trans_le (g.apply_nonneg 0))
  rw [posPart_eq_zero.mpr (sub_nonpos.mpr small),Flat.quote_zero one_pos,
    Panel.value_zero,add_zero] at tap
  refine (p.toFamily.local_copy hn φ hs T one_pos 1 x S (fun _ => Finset.mem_univ _) v ha.le).trans
    (add_le_add tap (Panel.value_le ?_))
  unfold A
  rw [div_one, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (le_add_of_nonneg_right zero_le_one)) he.le

theorem maskCost_marginal_paired (p : Ice μ G) (V : View Plane E) (x : E → G)
    {s r : Finset Plane} {t : ι → Finset Plane} (u : ι → E → G)
    (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (hx : View.copies s x ≤ V.center) (ht : (View.join fun i => View.copies (t i) (u i)) ≤ V.center)
    (bound : span r ≤ span s ⊔ mask t) (b : ℕ) (hb : 0 < b) :
    ∀ᶠ a in μ, p.center (V ⊔ View.copies r x) a ≤ p.center V a + 1 / (b:ℝ) := by
  let := Fintype.ofFinite ι
  have eq : x = ∑ i, u i := by
    funext e
    simpa only [finsum_eq_sum_of_fintype,Finset.sum_apply] using (hu e).symm
  have one (W : View Plane E) (hw : V ≤ W) (v : ↥r) :
      base p (W ⊔ View.copy v.val x) ≤ base p W + 0 := by
    rw [add_zero]
    have hc := View.center_mono hw
    refine read_at p W x v (span s ⊔ mask t) ?_ (fun P =>
      ((Cell.hull r).inner_le_support (Cell.mem_hull v.prop) P).trans (bound P))
    rw [Profile.toPL_sup]
    refine Bose.Read.sup (Bose.read_span _ (View.copies_le_iff.mp (hx.trans hc))) ?_
    rw [eq, map_sum]
    exact Bose.Read.sum fun i _ => (Bose.read_span _
      (View.copies_le_iff.mp ((View.le_join _ i).trans (ht.trans hc)))).mono (mask_le t i)
  have step := View.price_join_le_add (base p) V (fun v : ↥r => View.copy v.val x)
    (fun _ => 0) one
  have union : View.join (fun v : ↥r => View.copy v.val x) = View.copies r x := by
    ext y a c
    simp only [View.rel_join,View.rel_copy,View.rel_copies]
    exact ⟨fun h hy => h ⟨y,hy⟩ rfl,fun h v e => h (e.symm ▸ v.prop)⟩
  rw [union,Finset.sum_const_zero,add_zero] at step
  obtain ⟨_,good⟩ := Panel.le_rows.mp step () (1/(b:ℝ)) (by positivity)
  filter_upwards [good] with a ⟨_,_,e⟩
  simpa only [add_zero] using e

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end
