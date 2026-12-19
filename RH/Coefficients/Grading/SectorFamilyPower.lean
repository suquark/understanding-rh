module
public import RH.Coefficients.Grading.SectorFamilyView
public import RH.Coefficients.Sectors.Presentation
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
abbrev seen (V : View Plane X) (T : X → K) (u : Ω) := r.real V.layout (V.expand T) u

lemma view_live (V : View Plane X) (T : X → K) (h : V.expand T ≠ 0) (u : Ω) :
    r.view V T u = ↑(r.seen V T u) := by
  rw [view,seen,real,read_of _ h,WithBot.unbotD_coe]

omit [Finite L] in
lemma sector_live (a : Graded K L X I) {n : ℕ} {d : Deg X I} (h : a.sector n d ≠ 0) :
    (a.sectorView n d).expand (a.sector n d) ≠ 0 :=
  (not_congr ((a.sectorView_separates n d).expand_eq_zero _)).mpr h

include hv in
theorem view_pow (V : View Plane X) (T : X → K) (h : V.expand T ≠ 0) (n : ℕ) :
    ∀ᶠ u in G, r.view (V.pow n) (tpow T n) u = ↑((n:ℝ)*r.seen V T u) := by
  have eq : (V.layout.pow n).view.comap (fun x i => V.encode (x i)) = V.pow n := by
    ext; simp [Layout.pow]
  filter_upwards [r.realize hv _ _ eq (tpow T n),r.power V.layout h n] with u a b
  unfold tpow at a
  rw [View.push_tpi] at a
  rw [r.on_id,r.on_id,r.on_live _ _ (tpow_ne_zero h n)] at b
  erw [a,read_of _ (tpow_ne_zero h n)]
  exact congrArg (fun x : ℝ => (x : WithBot ℝ)) b
include hv in
lemma view_pull {L M : Type} [Finite L] [Finite M] (V : View Plane X)
    {A : Layout Plane L} {B : Layout Plane M} (T : X × L → K) (U : X × M → K)
    {f : M → L} (hf : B.Local A f)
    (he : ∀ x y, U (x,y) = T (x,f y)) :
    ∀ᶠ u in G, r.view (V.prod B.view) U u ≤ r.view (V.prod A.view) T u := by
  let := Fintype.ofFinite X
  have realize {Y : Type} [Finite Y] (L : Layout Plane Y) :
      (V.layout.prod L).view.comap (Prod.map V.encode id) = V.prod L.view := by ext; simp
  let g := fun y : V.Space × M => (y.1, f y.2)
  have h : (V.layout.prod B).Local (V.layout.prod A) g :=
      (V.layout.local_fst B).prod (hf.comp (V.layout.local_snd B))
  have eq : View.push (Prod.map V.encode id) U = fun z =>
        View.push (Prod.map V.encode id) T (g z) := by
      funext z
      rw [View.push_prod_left,View.push_prod_left,View.push_apply,View.push_apply]
      exact Finset.sum_congr rfl fun x _ => by simp only [g,he]
  filter_upwards [r.realize hv _ _ (realize A) T,r.realize hv _ _ (realize B) U,
    r.laws.pull (View.push (Prod.map V.encode id) T) h] with u a b c
  rw [a,b,eq]; exact c
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
