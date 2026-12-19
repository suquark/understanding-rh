module
public import RH.Coefficients.Grading.SectorFamilyBase
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

variable {Y : Type} [Finite Y] {V : View Plane X} {W : View Plane Y}

def disc (hv : IsNonarchimedean v) : Subring K where
  carrier := {c | v c ≤ 1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (hv a b).trans (max_le ha hb)
  one_mem' := by simp
  neg_mem' {a} ha := by change v (-a) ≤ 1; rwa [v.map_neg]
  mul_mem' {a b} ha hb := by
    change v (a*b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right ha (v.nonneg b)).trans (by rwa [one_mul])

variable (hv : IsNonarchimedean v)

abbrev view (V : View Plane X) (T : X → K) (u : Ω) :=
  read (r.val u) V.layout (V.expand T)

lemma monotone {M : Layout Plane X} {N : Layout Plane Y} {T : X → K} {U : Y → K}
    (h : M.IRes (disc hv) T N U) :
    ∀ᶠ u in G, read (r.val u) N U ≤ read (r.val u) M T := by
  let := Fintype.ofFinite X
  obtain ⟨f,hf,e⟩ := Layout.ires_iff.mp h
  exact r.laws.contract (hf.hom (disc hv).subtype) (fun i => (f i).prop) e

theorem view_ires {T : X → K} {U : Y → K}
    (h : V.IRes (disc hv) T W U) :
    ∀ᶠ u in G, r.view W U u ≤ r.view V T u :=
  r.monotone hv h

include hv in
theorem realize (M : Layout Plane Y) (f : X → Y) (h : M.view.comap f = V) (T : X → K) :
    ∀ᶠ u in G, r.view V T u = read (r.val u) M (View.push f T) := by
  have lo := View.ires_to_expand (disc hv) T M f h.ge
  have hi := View.ires_of_expand (disc hv) T M f h.le
  filter_upwards [r.monotone hv lo,r.monotone hv hi] with u a b
  exact le_antisymm a b

include hv in
theorem view_equiv {T : X → K} {U : Y → K}
    (e : X ≃ Y) (h : W.comap e = V) (eq : ∀ x, T x = U (e x)) :
    ∀ᶠ u in G, r.view V T u = r.view W U u := by
  have rev : V.comap e.symm = W := by rw [←h,View.comap_comap]; simp
  have hi := View.ires_equiv (disc hv) e h.le (fun x => (eq x).symm)
  have lo := View.ires_equiv (disc hv) e.symm rev.le (fun y => (eq _).trans
    (congrArg U (e.apply_symm_apply y)))
  filter_upwards [r.view_ires hv lo,r.view_ires hv hi] with u a b
  exact le_antisymm a b

include hv in
theorem view_prod (V : View Plane X) (W : View Plane Y) (T : X → K) (U : Y → K) :
    ∀ᶠ u in G, r.view (V.prod W) (tmul T U) u = r.view V T u + r.view W U u := by
  have h : (V.layout.prod W.layout).view.comap (Prod.map V.encode W.encode) =
      V.prod W := by ext; simp
  filter_upwards [r.realize hv _ _ h (tmul T U),
    r.laws.tensor V.layout W.layout (V.expand T) (W.expand U)] with u a b
  rw [View.push_tmul] at a
  exact a.trans b
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
