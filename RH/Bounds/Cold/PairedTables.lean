module
public import RH.Digits.Marginal.PairedThird
public import RH.Digits.Labels.Certificates
public import RH.Geometry.Width.Axis
import RH.Digits.Labels.Cell

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Profile
variable {Ω : Type*} {μ : Filter Ω} {K E G : Type}
  [Field K] [Finite E] [Nonempty E] {V A B C : View Plane E} {s : Finset Plane} {x : E → G}

/-- Only the central tuple is needed. An extension adds observations on that tuple. -/
private def Free (p : Ice μ K) (V A : View Plane E) : Prop :=
  ∀ W, V ≤ W → ∀ b : ℕ, 0 < b → ∀ᶠ u in μ,
    p.center (W ⊔ A) u ≤ p.center W u + 1/(b:ℝ)

variable {p : Ice μ K}

private lemma Free.step (h : Free p V A) (g : Free p (V ⊔ A) B) (e : C ≤ A ⊔ B) :
    Free p V C := by
  intro W hw b hb
  have pos : 0 < 2*b := by positivity
  have le : W ⊔ C ≤ (W ⊔ A) ⊔ B := by rw [sup_assoc]; exact sup_le_sup_left e _
  filter_upwards [p.center_mono le,h W hw _ pos,g _ (sup_le_sup hw le_rfl) _ pos] with u l a c
  have half : 1/((2*b:ℕ):ℝ) = (1/(b:ℝ))/2 := by push_cast; ring
  rw [half] at a c
  linarith

private lemma Free.sup (h : Free p V A) (g : Free p V B) : Free p V (A ⊔ B) :=
  h.step (B:=B) (fun W hw => g W (le_sup_left.trans hw)) le_rfl

private lemma Free.join {ι : Type} [Fintype ι] {U : ι → View Plane E}
    (h : ∀ i, Free p V (U i)) : Free p V (View.join U) := by
  rw [View.join_eq_sup]
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty =>
    intro W _ b _
    simp only [Finset.sup_empty,sup_bot_eq]
    exact .of_forall fun _ => le_add_of_nonneg_right (by positivity)
  | insert i t _ ih =>
    rw [Finset.sup_insert]
    exact (h i).sup ih

private lemma copied {J : Ice μ K} (h : V.center.HoldsOn s x) :
    Free J V (View.copies s x) := by
  intro W hw b _
  filter_upwards [J.center_sup_copies (h.mono (View.center_mono hw))] with u eq
  exact eq.trans_le (le_add_of_nonneg_right (by positivity))

private lemma covered {J : Ice μ K} {U : Cell} (h : V.center.HoldsOn U x)
    (hs : ∀ P, span s P ≤ U.support P) : Free J V (View.copies s x) :=
  copied (View.holdsOn_hull_iff.mp (h.subset ((Cell.support_le_support ..).mp hs)))

omit [Finite E] [Nonempty E] in
private lemma held {U : Cell} (e : View.copies U.vertices x ≤ V) : V.center.HoldsOn U x := by
  have hc := View.copies_le_iff.mp (e.trans V.le_center)
  simpa using ((View.holdsOn_hull_iff (V:=V) (s:=U.vertices) (x:=x)).mpr (fun z hz => (hc z hz).holds))

variable {q : ℕ} [Fact q.Prime] {f : Plane → ℝ}

private lemma vertices (J : Ice μ (ZMod q)) (h : V.Knows q x f)
    (hs : ∀ P, span s P ≤ max (f P) 0) : Free J V (View.copies s x) := by
  induction h generalizing s with
  | zero => exact copied fun z _ => View.holds_const _ z _
  | of_holds t h b =>
    refine covered (View.holdsOn_hull_iff.mpr h) fun P =>
      (hs P).trans (max_le ?_ ((Cell.hull t).support_nonneg P))
    rcases b P with n | ⟨z,hz,l⟩
    · exact n.trans ((Cell.hull t).support_nonneg P)
    · exact l.trans ((Cell.hull t).inner_le_support (Cell.mem_hull hz) P)
  | weaken_pos _ hg ih =>
    exact ih fun P => (hs P).trans (max_le (hg P) (le_max_right ..))
  | compute _ _ op ih ig =>
    refine ((ih hs).sup (ig hs)).step (B:=View.copies s _) (copied ?_) le_sup_right
    intro z hz
    exact (((View.has_copies hz _).holds.mono
      ((le_sup_left.trans le_sup_right).trans le_sup_left))).map₂
      ((View.has_copies hz _).holds.mono
      ((le_sup_right.trans le_sup_right).trans le_sup_left)) op
  | @hull _ x U W _ _ ih ig =>
    have a := ih (s:=U.vertices) (by simp [Cell.profile_apply])
    have b := ig (s:=W.vertices) (by simp [Cell.profile_apply])
    refine (a.sup b).step (B:=View.copies s x) (covered (U:=U⊔W) ?_ ?_) le_sup_right
    · exact View.holdsOn_sup_iff.mpr
        ⟨held (le_sup_left.trans le_sup_right),held (le_sup_right.trans le_sup_right)⟩
    · exact fun P => (hs P).trans (max_le le_rfl ((U ⊔ W : Cell).support_nonneg P))
  | @complete ι _ _ x U y t _ hx hy e bound ih ig =>
    have a := ih (s:=U.vertices) (by simp [Cell.profile_apply])
    have d := Free.join (U:=fun i => View.copies (t i).vertices (y i))
      (fun i => ig i (by simp [Cell.profile_apply]))
    refine (a.sup d).step (B:=View.copies s x) ?_ le_sup_right
    intro W hw b hb
    refine Marginal.maskCost_marginal_paired J W x (s:=U.vertices) (t:=fun i => (t i).vertices)
      y (by simpa only [finsum_eq_sum_of_fintype] using e)
      ((le_sup_left.trans le_sup_right).trans (hw.trans W.le_center))
      ((le_sup_right.trans le_sup_right).trans (hw.trans W.le_center)) ?_ b hb
    intro P
    refine (hs P).trans (max_le ?_ ((span _ ⊔ mask _ : Profile).apply_nonneg P))
    rcases bound P with a | l
    · exact le_sup_of_le_left (by rw [span_vertices]; exact a)
    exact le_sup_of_le_right ((le_mask_apply _).mpr fun i => by
      rw [span_vertices]; exact l i)

variable {B ι : Type} [AddCommGroup B] [Finite ι] [Nonempty ι]

/-- Add the difference at the horizontal site, then subtract it from its
share. This changes only the total. The reverse translation recovers all tuples. -/
theorem View.Knows.predecessor_paired [Finite B] {y w : E → B}
    (h : V.Knows q (y-w) (fun P => max (P 0) 0)) (J : Ice μ (ZMod q))
    (t : ι → Finset Plane) (i₀ : ι) (hi₀ : t i₀ = {axis}) (b : ℕ) (hb : 0 < b) :
    ∀ᶠ a in μ, J.maskCost V w t a ≤ J.maskCost V y t a + 1/(b:ℝ) := by
  let W := V.read y t
  have cheap := vertices (s:={axis}) J (h.comap_of_le Shares.base
      ((V.comap_le_read y t).trans le_sup_left)) (by
        intro P
        simp [span,Cell.profile_apply,axis_inner])
  let C := W ⊔ View.copies {axis} ((y-w) ∘ Shares.base)
  have move := DigitSum.shift_one J V y w t i₀ C le_sup_left (by rw [hi₀]; exact le_sup_right)
  filter_upwards [move,cheap W le_rfl b hb] with a bound move
  change J.center C a ≤ J.center (V.read y t) a + _ at move
  unfold Ice.maskCost
  linarith

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
