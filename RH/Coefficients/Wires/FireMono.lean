module
public import RH.Geometry.Sharing.Lanes.PaperCut
public import RH.Coefficients.Wires.FireGates
public import RH.Coefficients.Wires.FireMix
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

/-! ## Literal presence of taps -/

/-- A literal extension remembers where each column was put. -/
private structure HeatSub (T U : Bose R L X) where
  label : U.label = T.label
  row : U.row = T.row
  idx : T.I → U.I
  tap (i) : U.tap (idx i) = T.tap i
  loc (i) : U.loc (idx i) = T.loc i

private def HeatSub.addTap {T U : Bose R L X}
    (h : T.HeatSub U) (a : Pair) (z : Signal R L X) : T.HeatSub (U.addTap a z) :=
  ⟨h.label, h.row, fun i => .inl (h.idx i), h.tap, h.loc⟩

-- Variation of `mapDomain_apply` for noninjective f.
private lemma heat_fiber {A B : Type} [Finite A] (f : A → B) (x y : A →₀ ℕ) (b : B)
    (h : ∀ a, f a = b → x a = y a) :
    x.mapDomain f b = y.mapDomain f b := by
  classical
  let := Fintype.ofFinite A
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : f a = b
  · rw [h _ ha]
  · simp [ha]

variable [Finite L] [Finite X] [Finite Y]
  (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1) (t : ℝ)

include hnv hj₀
private lemma fire_gather (T : Bose R L X) (U : Bose R L Y)
    {f : X → Y} (hf : Function.Injective f) (hl : T.label.center ≤ U.label.center)
    (hr : ∀ x, U.row (f x) = T.row x)
    (g : T.I → U.I) (ht : ∀ i, U.tap (g i) = Signal.rename f (T.tap i))
    (hg : ∀ i, U.loc (g i) = T.loc i)
    (w : BoseWeight K L X) :
    T.fire P j₀ t w ≤ U.fire P j₀ t (BoseWeight.rename f w) := by
  -- Send row indices via f; gather tap powers along g.
  refine fire_le_copy P j₀ hnv hj₀ t U T _ _ (fun d => (d.1.mapDomain f, d.2.mapDomain g)) hl ?_ ?_ ?_
  · intro s d e h
    simp only [View.rel_comap, seat_rel] at h ⊢
    constructor
    · intro y hy
      refine heat_fiber _ _ _ _ ?_
      rintro x rfl
      exact h.1 x (by rwa [← hr])
    · intro j hj
      refine heat_fiber _ _ _ _ ?_
      rintro i rfl
      exact h.2 i (by rwa [← hg])
  · intro l d
    have h : U.powers (d.2.mapDomain g) = Signal.rename f (T.powers d.2) := by
      unfold powers
      rw [Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]), map_finsuppProd]
      simp only [ht, map_pow]
    simp only [hotEntry, h, plainSeries_rename, BoseWeight.rename_apply, ← map_mul]
    simpa only [Finsupp.embDomain_eq_mapDomain] using!
      (MvPowerSeries.coeff_embDomain_rename ⟨f, hf⟩ _ d.1).symm
  · intro _ d _
    simp only [score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum_mapDomain_index_inj hf]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    simp only [hr, hg, le_refl]

private lemma heat_sub_le {T U : Bose R L X} (h : T.HeatSub U) (w : BoseWeight K L X) :
    T.fire P j₀ t w ≤ U.fire P j₀ t w := by
  nth_rw 2 [← BoseWeight.rename_id w]
  refine fire_gather P j₀ hnv hj₀ t T U Function.injective_id (by rw [h.label]) (fun x => ?_)
    h.idx (fun i => ?_) h.loc w
  · rw [h.row]; rfl
  · rw [Signal.rename_id, h.tap]

/-! ## Convexity -/

attribute [local implicit_reducible] place addTap addTaps

/-! ## Free taps -/

variable {t : ℝ} (ht : 0 < t)
include ht

open OAI.NumberTheory.Transcendence.Tensor

private lemma fire_addTap_lower (T : Bose R L X) (z : Signal R L X)
    (s : Plane) {a b : ℝ} (h : b ≤ a) (w : BoseWeight K L X) :
    (T.addTap ⟨s, b⟩ z).fire P j₀ t w ≤ (T.addTap ⟨s, a⟩ z).fire P j₀ t w := by
  refine fire_le_copy P j₀ hnv hj₀ t (T.addTap ⟨s, a⟩ z) (T.addTap ⟨s, b⟩ z) w w id
    le_rfl ?_ (fun _ _ => rfl) ?_
  · intro _ _ _
    simp only [View.rel_comap, id_eq, seat_addTap]
    exact id
  · intro l e _
    rw [score_split, score_split]
    simp only [id_eq]
    gcongr

/-- A tap derivable in a starting system is free in any literal tap extension. -/
private lemma Taps.heat_free {T U : Bose R L X} {z : Signal R L X} {a : Pair}
    (hz : T.Taps z a) (h : T.HeatSub U) (w : BoseWeight K L X) :
    (U.addTap a z).fire P j₀ t w ≤ U.fire P j₀ t w := by
  induction hz generalizing U with
  | tap i =>
    refine heat_sub_le P j₀ hnv hj₀ t (T := U.addTap (T.loc i) (T.tap i)) (U := U)
      ⟨rfl,rfl,Sum.elim id (fun _ : Unit => h.idx i), ?_, ?_⟩ w
    · rintro (j|_)
      · rfl
      · exact h.tap i
    · rintro (j|_)
      · rfl
      · exact h.loc i
  | row x =>
    rw [← h.row]
    exact fire_addTap_row U P j₀ hnv hj₀ t w x
  | has hx =>
    exact fire_addTap_C U P j₀ hnv hj₀ t w _ (h.label.symm ▸ hx) (.inl rfl)
  | zero a =>
    simpa only [map_zero] using fire_addTap_C U P j₀ hnv hj₀ t w a (z := 0)
      (fun _ _ _ => rfl) (.inr rfl)
  | add _ _ ix iy =>
    exact (fire_addTap_add U P j₀ hnv hj₀ t w _ _ _).trans ((iy (h.addTap ..)).trans (ix h))
  | mul _ _ ix iy =>
    exact (fire_addTap_mul U P j₀ hnv hj₀ t w _ _ _ _ _).trans ((iy (h.addTap ..)).trans (ix h))
  | convex _ _ hu hv hs ia ib =>
    exact fire_combo P j₀ hnv t U w _ _ _ hu hv hs (ia h) (ib h)
  | cover hs _ ha ih =>
    refine Pair.cut_mem_of_rows
      (A := {a : Pair | (U.addTap a _).fire P j₀ t w ≤ U.fire P j₀ t w})
      ?_ ?_ hs (fun q hq => ih q hq h) ha
    · intro a ha b hb _ _ hu hv hsum
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      exact fire_combo P j₀ hnv t U w _ a b hu hv hsum ha hb
    intro s x y hba hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    exact (fire_addTap_lower P j₀ hnv hj₀ ht U _ s hba w).trans hb
  | lower _ he ia =>
    exact (fire_addTap_lower P j₀ hnv hj₀ ht U _ _ he w).trans (ia h)

/-- Append the requested columns in their given indexing. Only indices are
compared. No equality test on signals, sites or intercepts is needed. -/
private lemma heat_packed (T : Bose R L X) {J : Type}
    (a : J → Pair) (z : J → Signal R L X) (h : ∀ j, T.Taps (z j) (a j))
    (w : BoseWeight K L X) (s : Finset J) :
    (T.addTaps (fun j : s => a j) (fun j : s => z j)).fire P j₀ t w = T.fire P j₀ t w := by
  classical
  let V (u : Finset J) := T.addTaps (fun j : u => a j) (fun j : u => z j)
  let sub (u) : T.HeatSub (V u) := ⟨rfl,rfl,Sum.inl,fun _ => rfl,fun _ => rfl⟩
  refine le_antisymm ?_ (heat_sub_le P j₀ hnv hj₀ t (sub s) w)
  change (V s).fire P j₀ t w ≤ _
  induction s using Finset.cons_induction with
  | empty =>
    refine heat_sub_le P j₀ hnv hj₀ t (T := V ∅) (U := T)
      ⟨rfl,rfl,Sum.elim id (fun j : (∅ : Finset J) => False.elim (Finset.notMem_empty _ j.2)),?_,?_⟩ w
    · rintro (i|⟨j,hj⟩)
      · rfl
      · exact (Finset.notMem_empty _ hj).elim
    · rintro (i|⟨j,hj⟩)
      · rfl
      · exact (Finset.notMem_empty _ hj).elim
  | cons i s hi ih =>
    let g : (V (s.cons i hi)).I → ((V s).addTap (a i) (z i)).I :=
      Sum.elim (fun j => .inl (.inl j)) fun j =>
        if he : j.val = i then .inr () else
          .inl (.inr ⟨j.val,(Finset.mem_cons.mp j.property).resolve_left he⟩)
    refine le_trans ?_ (((h i).heat_free P j₀ hnv hj₀ ht (sub s) w).trans ih)
    refine heat_sub_le P j₀ hnv hj₀ t (T := V (s.cons i hi)) (U := (V s).addTap (a i) (z i)) ⟨rfl,rfl,g,?_,?_⟩ w
    · rintro (j|⟨j,hj⟩)
      · rfl
      · by_cases he : j = i <;> simp [g,V,he,addTap,addTaps]
    · rintro (j|⟨j,hj⟩)
      · rfl
      · by_cases he : j = i <;> simp [g,V,he,addTap,addTaps]

lemma fire_mono {T : Bose R L X} {U : Bose R L Y}
    {f : X → Y} (h : T.Embeds U f) (w : BoseWeight K L X) :
    T.fire P j₀ t w ≤ U.fire P j₀ t (BoseWeight.rename f w) := by
  let := Fintype.ofFinite T.I
  let z (i : T.I) := Signal.rename f (T.tap i)
  rw [← heat_packed P j₀ hnv hj₀ ht U T.loc z h.tap (BoseWeight.rename f w) Finset.univ]
  let V := U.addTaps (fun i : (Finset.univ : Finset T.I) => T.loc i)
    (fun i : (Finset.univ : Finset T.I) => z i)
  exact fire_gather P j₀ hnv hj₀ t T V h.inj h.label h.row
    (fun i => .inr ⟨i,Finset.mem_univ i⟩) (fun _ => rfl) (fun _ => rfl) w

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
