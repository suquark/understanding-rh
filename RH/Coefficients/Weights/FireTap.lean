module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Weights.FireInsertion
public import RH.Coefficients.Masks.ProofTap
import all RH.Coefficients.Masks.ProofPath
import all RH.Coefficients.Masks.ProofTap
import RH.Geometry.Integration.Quote
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
open Bose Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
  {R L X Y I J : Type} [CommRing R]

namespace Cook
lemma path_bound [Finite L] [Finite X] [Finite Y] [Finite I] [Finite J] [Nonempty J]
    (S : Cook R K G v₀) (hcal : S.P.Calibrated) (T : Bose R L X)
    (b : J → Pair) {z : Signal R L X} {g : PL}
    (h0 : env b 0 < g 0)
    (x : Y → Signal R L X) (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    (hx : ∀ y, T.Taps (x y) (r y))
    (s : I → Finset Y) (hs : ∀ i, (s i).Nonempty)
    (hz : ∀ i, ∑ y ∈ s i, x y = z)
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p) :
    (T.addTaps b (fun _ => z)).fire S.P S.j S.t ≤ T.fire S.P S.j S.t +
      value G (quote S.t (env b - g)⁺) := by
  let := Fintype.ofFinite Y
  -- Choose pivots d i and a best reference path i₀.
  obtain ⟨ig, hig⟩ := hg 0
  have : Nonempty I := ⟨ig⟩
  have : Nonempty Y := (hs ig).to_subtype.map Subtype.val
  choose d hmem hmin using fun i =>
    (s i).exists_min_image (fun y => (r y).b) (hs i)
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i => (r (d i)).b)
  -- Model taps the relation (reference path minus given path)
  -- at each pivot, and includes all coordinate taps.
  let B := coeff (R := R) (s i₀)
  let A := Sum.elim coord (fun i => B - coeff (s i))
  let a := Sum.elim r (fun i => r (d i))
  have hf : Full r a A := fun y => ⟨.inl y, rfl, rfl⟩
  have hreg : Regular r a A := by
    rintro (y | i) u hu
    · obtain rfl : u = y := of_not_not fun h => hu (coord_ne h)
      exact .refl _
    · apply below_of_le r hinj
      by_cases h : u ∈ s i
      · exact hmin i u h
      · have hm : u ∈ s i₀ := by
          by_contra hn
          exact hu (show coeff (s i₀) u - coeff (s i) u = (0 : R) by
            rw [coeff_out hn, coeff_out h, sub_zero])
        exact (hmax i).trans (hmin i₀ u hm)
  have hb : Regular r b (fun _ => B) := by
    intro j y hy
    have hm : y ∈ s i₀ := of_not_not fun h => hy (coeff_out h)
    have hj : (b j).b ≤ env b 0 := by simpa using le_env b j 0
    have hc : g 0 ≤ (r (d ig)).b := by simpa using hig _ (hmem ig)
    exact .inr ((hj.trans_lt h0).trans_le ((hc.trans (hmax ig)).trans (hmin i₀ y hm)))
  -- Actual system meets all model requests. The relations
  -- evaluate to zero.
  have hB : Signal.lin B x = z := (lin_coeff _ _).trans (hz _)
  have ha : ∀ j, T.Taps (Signal.lin (A j) x) (a j) := by
    rintro (y | i)
    · simpa [a, A] using hx y
    · simp only [A, Sum.elim_inr, lin_sub, hB, lin_coeff, hz, sub_self]
      exact .zero _
  -- After extrusion the model has the required taps.
  obtain ⟨W, _, _, offsets, hl, v, hv, he, hall⟩ :=
    path_taps r hinj hg d hmem hmin i₀ hmax
  rw [← hB, ← (S.cost_finite hreg).cancel.add_le_add_iff_right,
    add_right_comm (T.fire S.P S.j S.t), add_assoc]
  refine (S.increment r a A b (fun _ => B) T x hx ha).trans
    (add_le_add_right (S.spread_cost_insertion hcal hreg hf B hb h0 hl hv he ?_) _)
  let M := model r (spread a offsets) (fun ix => A ix.1)
  intro k
  obtain ⟨i, hi⟩ := hall k
  have hp : M.Taps (Signal.lin (coeff (s i)) Signal.var) (v k) := by
    rw [lin_coeff]
    refine Taps.sum fun y hy => ?_
    obtain ⟨u,e⟩ := hi y hy
    rw [e,← lin_coord y Signal.var]
    exact model_taps r (spread a offsets) (fun ix => A ix.1) (.inl y,u)
  have hr : M.Taps (Signal.lin (B - coeff (s i)) Signal.var) (v k) := by
    obtain ⟨u,e⟩ := hi _ (hmem i)
    rw [e]
    exact model_taps r (spread a offsets) (fun ix => A ix.1) (.inr i,u)
  simpa only [lin_sub, sub_add_cancel, M] using hr.add hp

private lemma selected [Finite L] [Finite X] [Finite J] [Nonempty J]
    (S : Cook R K G v₀) (hcal : S.P.Calibrated) (T : Bose R L X)
    (b : J → Pair) {z : Signal R L X} {g : PL}
    (h : T.Read z g) {ε : ℝ} (hε : 0 < ε) (hs : ε < g 0 - env b 0) :
    (T.addTaps b (fun _ => z)).fire S.P S.j S.t ≤ T.fire S.P S.j S.t +
      value G (quote S.t (env b - (g - PL.const ε))⁺) := by
  obtain ⟨Y, I, _, _, x, r, s, hx, hs', hz, hg⟩ := Setup.paths h
  obtain ⟨r', hinj, hr⟩ := Pair.exists_b_injective_approx r hε
  refine S.path_bound hcal T b (g := g - PL.const ε) (show env b 0 < g 0 - ε by linarith)
    x r' hinj (fun y => (hx y).tapped.2 _ (fun p => (hr y p).2.le)) s hs' hz ?_
  intro p
  obtain ⟨i, hi⟩ := hg p
  exact ⟨i, fun y hy => (sub_le_sub (hi y hy) le_rfl).trans (hr y p).1.le⟩

/-- Only the small increment is charged. Its bound is uniform in the scale. -/
private lemma perturb_bound (S : Cook R K G v₀) {f g : PL} {r ε : ℝ}
    (hr : 0 < r) (he : 0 < ε) (gap : ∀ p : Plane, ‖p‖ ≤ r → f p < g p - ε) :
    quote S.t (f - (g - PL.const ε))⁺ ≤ quote S.t (f - g)⁺ + ε * (16 / r) := by
  have h0 := gap 0 (by simpa using hr.le)
  have ha := Flat.excess (f:=f) (g:=g) (h0.trans (sub_lt_self _ he))
  have hb := Flat.excess (f:=f) (g:=g - PL.const ε) h0
  rw [← sub_le_iff_le_add']
  have sum := (hb.sub ha).quote_add ha S.ht
  rw [sub_add_cancel] at sum
  rw [sum,add_sub_cancel_right]
  refine ArcCost.radial_cap S.ht (hb.sub ha) hr he ?_ ?_
  · intro p hp
    change (f p - (g p - ε))⁺ - (f p - g p)⁺ ≤ 0
    rw [posPart_eq_zero.mpr (sub_nonpos.mpr (gap p hp).le)]
    exact sub_nonpos.mpr (posPart_nonneg _)
  · intro p
    change (f p - (g p - ε))⁺ - (f p - g p)⁺ ≤ ε
    rw [sub_le_iff_le_add]
    exact max_le (by linarith only [le_posPart (f p - g p)]) (add_nonneg he.le (posPart_nonneg _))

/-- Cost of adding a batch of taps in an arbitrary system. -/
lemma taps [Finite L] [Finite X] [Finite J] [Nonempty J]
    (S : Cook R K G v₀) (hcal : S.P.Calibrated) (T : Bose R L X)
    (b : J → Pair) {z : Signal R L X} {g : PL}
    (h : T.Read z g) (h0 : env b 0 < g 0) :
    (T.addTaps b (fun _ => z)).fire S.P S.j S.t ≤ T.fire S.P S.j S.t +
      value G (quote S.t (env b - g)⁺) := by
  let δ := (g 0 - env b 0)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr h0)
  obtain ⟨L,hL⟩ := (env b - g).isPL.exists_lipschitz
  let r := δ / (L + 1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  refine le_eps fun y hy => ?_
  let ε := min (δ/2) (y / (16 / r))
  have he : 0 < ε := by unfold ε; positivity
  have hε : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hu := (le_div_iff₀ (show 0 < 16/r by positivity)).mp (min_le_right (δ/2) (y/(16/r)))
  have hd : ε < g 0 - env b 0 := by unfold δ at hε; linarith
  rw [add_assoc,← value_add]
  refine (S.selected hcal T b h he hd).trans (add_le_add_right (value_le
    ((S.perturb_bound hr he ?_).trans (add_le_add_right hu _))) _)
  intro p hp
  have hh := (le_div_iff₀' (show 0 < (L + 1 : ℝ) by positivity)).mp hp
  have hb : |(env b p - g p) - (env b 0 - g 0)| ≤ L * ‖p‖ := by
    simpa only [Real.dist_eq,dist_zero_right,PL.sub_apply] using hL.dist_le_mul p 0
  unfold δ at hh hε
  linarith only [hh,hε,(abs_le.mp hb).2,norm_nonneg p]

end Cook
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
