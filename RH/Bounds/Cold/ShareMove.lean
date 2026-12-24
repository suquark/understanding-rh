-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Cold.PairedConvex
public import RH.Prices.Rules.Scale
public import RH.Bounds.Demand.DemandSeats

/-! A free letter is recorded on R. Its injective image on L may
depend on x, an old label known at zero. Keep the old coefficients
throughout. Additive shares and shifted row tables use this
same charge. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Real Certified Certified.Watch PriceDescent PriceDescent.Window
open scoped Classical
namespace ShareTransfer

lemma scaled_width (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    (Cell.hull (s.image (a • ·))).width = a * (Cell.hull s).width := by
  rw [Cell.width_hull,Cell.width_hull,← Flat.width_image_smul _ ha,Finset.image_insert,smul_zero]

variable {k E X A D : Type} [Field k] {Ω : Type*} {G : Filter Ω} (J : Ice G k)
    (V : View Plane E) (x : E → X) (f : X → A → D) (L R : Finset Plane)

def images : View Plane (E × A) :=
  V.comap Prod.fst ⊔ (View.copy 0 Prod.snd ⊔
    (View.copies L (fun z => f (x z.1) z.2) ⊔ View.copies R Prod.snd))

lemma pair_sep (hv : V.Separates) : (images V x f L R).Separates :=
  fun _ _ h => Prod.ext (hv fun i => (h i).1) ((h 0).2.1 rfl)

private lemma tiled_ne {T : E → k} (A : Type) [Nonempty A] (nz : T ≠ 0) :
    tmul T (1:A → k) ≠ 0 :=
  fun h => nz (funext fun e => by simpa using congrFun h (e,Classical.arbitrary A))

variable [Finite E] [Finite A] [Nonempty A] {T : E → k}

lemma nats (T : E → k) (u : Ω) :
    J.toFamily.seen V T u = J.score u (seen V T) * log 2 := by
  by_cases nz : V.expand T = 0
  · have z : seen V T = 0 := Raw.obj_zero.mpr nz
    rw [z,J.score_zero,zero_mul]
    change J.toFamily.real _ (V.expand T) u = 0
    simp [nz,Family.real]
  exact (J.score_price _ _ nz u).symm

lemma known (hv : V.Separates) (nz : T ≠ 0) (hf : ∀ i, Function.Injective (f i))
    (h : ∀ i ∈ L, V.Has i x) :
    ∀ᶠ u in G, J.toFamily.seen (images V x f L R) (tmul T 1) u =
      J.toFamily.seen V T u + (Cell.hull (L ∪ R)).width * log (Nat.card A) := by
  let W := View.copies (L ∪ R) (id : A → A)
  have eq : images V x f L R = V.prod W.center := by
    ext p z w
    constructor
    · rintro ⟨old,o,l,r⟩
      refine ⟨old,fun hp => ?_,o⟩
      rcases Finset.mem_union.mp hp with hl|hr
      · exact hf _ ((l hl).trans (congrArg (fun i => f i w.2) (h p hl old).symm))
      exact r hr
    · rintro ⟨old,lr,o⟩
      refine ⟨old,o,fun hl => ?_,fun hr => lr (Finset.mem_union_right _ hr)⟩
      exact congrArg₂ f (h p hl old) (lr (Finset.mem_union_left _ hl))
  have loc : (V.layout.prod W.center.layout).view.comap (Prod.map V.encode W.center.encode) =
      V.prod W.center := by ext; simp
  have liveV : seen V T ≠ 0 := Raw.obj_ne.mpr ((hv.expand_eq_zero _).not.mpr nz)
  have liveW : seen W.center (1:A → k) ≠ 0 := Raw.obj_ne.mpr (Ice.center_live W)
  filter_upwards [eventually_map.mp (Direct.realize J.width_reading _ _ loc (tmul T 1)),
    J.score_mul liveV liveW, J.center_copies_width A (L ∪ R)] with u e mul lab
  rw [View.push_tmul] at e
  change J.score u _ = J.score u (seen V T * seen W.center (1:A → k)) at e
  rw [eq,nats,nats,e,mul,add_mul,← lab,← J.score_center]
  rfl

lemma convex (hv : V.Separates) (nz : T ≠ 0) (hf : ∀ i, Function.Injective (f i))
    (hx : V.Has 0 x) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ᶠ u in G, J.toFamily.seen (images V x f (L.image (a • ·)) (R.image (a • ·))) (tmul T 1) u -
      J.toFamily.seen V T u ≤ a * (J.toFamily.seen (images V x f L R) (tmul T 1) u -
        J.toFamily.seen V T u) := by
  let P : View Plane (E × A) := V.comap Prod.fst ⊔ View.copy 0 Prod.snd
  let W : View Plane (E × A) := View.copies L (fun z => f (x z.1) z.2) ⊔ View.copies R Prod.snd
  have mix := J.join_mix P W (fun _ => 0) id (tmul T 1)
    (sub_nonneg.mpr ha1) ha (sub_add_cancel ..)
  have eq : (1-a) • (fun _ : Plane => (0:Plane)) + a • (id : Plane → Plane) =
      (a • ·) := by ext; simp
  have at_t (t : ℝ) : P ⊔ W.map (t • ·) = images V x f (L.image (t • ·)) (R.image (t • ·)) := by
    simp only [P,W,View.map_sup,View.map_copies,sup_assoc,images]
  rw [eq,View.map_id,at_t,show (fun _ : Plane => (0:Plane)) = ((0:ℝ) • ·) by ext; simp,
    at_t,show P ⊔ W = images V x f L R by exact sup_assoc ..] at mix
  have free := known J V x f (L.image ((0:ℝ) • ·)) (R.image ((0:ℝ) • ·)) hv nz hf (by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    rwa [zero_smul])
  rw [← Finset.image_union,scaled_width _ le_rfl,zero_mul,zero_mul] at free
  filter_upwards [mix,free] with u h z
  rw [z] at h
  linarith only [h]

variable [Finite X] [Nonempty X]

lemma carry (hv : V.Separates) (nz : T ≠ 0) (hf : ∀ i, Function.Injective (f i))
    (hx : V.Has 0 x) {a δ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hd : 0 < δ) :
    ∀ᶠ u in G, (Cell.hull (L ∪ R)).width * log (Nat.card A) ≤
      J.toFamily.seen (images V x f L R) (tmul T 1) u - J.toFamily.seen V T u +
        a * (Cell.hull L).width * log (Nat.card X) + δ := by
  let U := V ⊔ View.copies (L.image (a • ·)) x
  have hu : U.Separates := fun _ _ h => hv fun i => (h i).1
  have same : images U x f L R =
      images V x f L R ⊔ View.copies (L.image (a • ·)) (x ∘ Prod.fst) := by
    ext p i j
    exact and_right_comm
  have nt := tiled_ne A nz
  have fee := Direct.exposure J.table (images V x f L R) (tmul T 1)
    (x ∘ Prod.fst) {0} (L.image (a • ·)) (Finset.singleton_nonempty _) (by
      intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      exact fun _ _ h => hx h.1) (((pair_sep V x f L R hv).expand_eq_zero _).not.mpr nt) hd
  have z : Flat.width {(0:Plane)} = 0 := by
    rw [← Cell.width_hull_of_zero_mem (Finset.mem_singleton_self (0:Plane)),
      Cell.hull_singleton, Cell.width_seg, norm_zero]
  have free := known J U x f (L.image (a • ·)) (R.image (a • ·)) hu nz hf
    (fun _ hi => (View.has_copies hi x).mono le_sup_right)
  rw [← Finset.image_union,scaled_width _ ha.le] at free
  have ord := (View.ires_mono (⊤ : Subring k) T (le_sup_left : V ≤ U)).res
  filter_upwards [convex J U x f L R hu nz hf (hx.mono le_sup_left) ha.le ha1,
    eventually_map.mp fee, eventually_map.mp (Direct.raw J.width_reading ord), free] with u c e m h
  rw [← same,Finset.singleton_union,← Cell.width_hull,scaled_width _ ha.le,z,sub_zero,
    ← nats,← nats] at e
  rw [h,add_sub_cancel_left,mul_assoc] at c
  have lo := le_of_mul_le_mul_left c ha
  have mo : J.toFamily.seen V T u ≤ J.toFamily.seen U T u := by
    rw [nats,nats]
    exact mul_le_mul_of_nonneg_right m Ice.logTwo.le
  linarith only [lo,mo,e]

theorem injection_lower (hv : V.Separates) (nz : T ≠ 0)
    (hf : ∀ i, Function.Injective (f i)) (hx : V.Has 0 x) :
    ∀ᶠ u in G, J.toFamily.seen V T u + (Cell.hull (L ∪ R)).width * log (Nat.card A) ≤
      J.toFamily.seen (images V x f L R) (tmul T 1) u := by
  let B := (Cell.hull (L ∪ R)).width * log (Nat.card A)
  have nt := tiled_ne A nz
  have nv := (hv.expand_eq_zero _).not.mpr nz
  have nw := ((pair_sep V x f L R hv).expand_eq_zero _).not.mpr nt
  suffices h : ∀ᶠ u in G, B ≤ J.toFamily.seen (images V x f L R) (tmul T 1) u -
      J.toFamily.seen V T u from h.mono fun _ h => le_sub_iff_add_le'.mp h
  simp only [Family.seen,J.toFamily.on_live _ _ nv,J.toFamily.on_live _ _ nw]
  apply J.closed.le (f:=.fixed B) (g:=.sub (.var (Live.of _ _ nw)) (.var (Live.of _ _ nv)))
  intro δ hd
  let C := (Cell.hull L).width * log (Nat.card X)
  let a := min 1 (δ/2 / (1+|C|))
  have ha : 0 < a := by unfold a; positivity
  have enough : a * C ≤ δ / 2 := by
    exact (mul_le_mul_of_nonneg_left (show C ≤ 1 + |C| by linarith only [le_abs_self C]) ha.le).trans
      ((le_div_iff₀ (by positivity : 0 < 1+|C|)).mp (min_le_right ..))
  filter_upwards [carry J V x f L R hv nz hf hx ha (min_le_left ..) (half_pos hd)] with u h
  simp only [Patch.Line.val]
  rw [← J.toFamily.on_live _ _ nv,← J.toFamily.on_live _ _ nw]
  unfold C at enough
  unfold B
  unfold Family.seen at h
  linarith only [enough,h]

end ShareTransfer
end
