module
public import RH.Coefficients.Grading.SectorFamilyView
public import RH.Coefficients.Weights.FireTranslate
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

variable {Y : Type} [Finite Y] {V : View Plane X} {W : View Plane Y}

abbrev see (V : View Plane X) (T : X → K) (u : Ω) := r.real V.layout (V.expand T) u

variable (hv : IsNonarchimedean v)
include hv

lemma see_comap (W : View Plane Y) (f : X → Y) (T : X → K) :
    ∀ᶠ u in G, r.see W (View.push f T) u = r.see (W.comap f) T u := by
  have h : W.layout.view.comap (W.encode ∘ f) = W.comap f := by
    rw [← View.comap_comap,View.comap_encode]
  filter_upwards [r.realize hv W.layout _ h T] with u e
  refine Eq.symm ?_
  unfold see real
  rw [show read _ _ _ = _ from e]
  simp only [View.expand,View.push_push]

lemma see_map {J : Type} (V : View J X) (f : J → Plane) (T : X → K) :
    ∀ᶠ u in G, r.see (V.map f) T u = r.real (V.layout.map f) (V.expand T) u := by
  filter_upwards [r.realize hv (V.layout.map f) V.encode
    (by rw [Layout.view_map,View.comap_map,View.comap_encode]) T] with u e
  exact congrArg (WithBot.unbotD 0) e

theorem see_shift (V : View Plane X) (z : Plane) (T : X → K) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in G, |r.see (V.map (· + z)) T u - r.see V T u| ≤ δ := by
  have e : ∀ᶠ u in G, |r.real (V.layout.map (· + z)) (V.expand T) u -
          r.real V.layout (V.expand T) u| ≤ δ := by
    by_cases h : V.expand T = 0
    · simp [h,real,hd.le]
    exact r.shifted V.layout _ h z hd
  filter_upwards [r.see_map hv V (· + z) T,e] with u a b
  rw [a]
  exact b

theorem see_mix {J : Type} (V : View J X) (f g : J → Plane) (T : X → K)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) (hd : 0 < δ) :
    ∀ᶠ u in G, r.see (V.map (a • f + b • g)) T u ≤
      a * r.see (V.map f) T u + b * r.see (V.map g) T u + δ := by
  have lin : ∀ᶠ u in G, r.real (V.layout.map (a • f + b • g)) (V.expand T) u ≤
      a * r.real (V.layout.map f) (V.expand T) u + b * r.real (V.layout.map g) (V.expand T) u + δ := by
    by_cases e : V.expand T = 0
    · simp [e,real,hd.le]
    rw [show a = 1-b by linarith]
    exact r.convexWithin _ _ e f g ⟨hb,by linarith⟩ hd
  filter_upwards [r.see_map hv V f T,r.see_map hv V g T,
    r.see_map hv V (a • f + b • g) T,lin] with u p q k l
  rw [p,q,k]
  exact l

theorem see_two_money (a b : Plane) (J : Type) [Finite J] [Nonempty J] :
    ∀ᶠ u in G, r.see (View.copies {a,b} (id : J → J)) 1 u = r.real (Layout.wire a b J) (wire J K) u := by
  let f (j : J) := (j,j)
  have hj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have he : (Layout.wire a b J).view.comap f = View.copies {a,b} id := by
    ext s x y
    simp [Layout.wire,f,or_imp]
  have eq : View.push f (1 : J → K) = wire J K := by
    funext x
    rcases x with ⟨i,j⟩
    by_cases e : i = j
    · subst j
      rw [show (i,i) = f i from rfl, View.push_injective _ hj]
      simp [wire,f]
    · rw [View.push_of_notMem _ _ (by rintro ⟨k,h⟩; exact e ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)))]
      simp [wire,e]
  filter_upwards [r.realize hv _ _ he (1 : J → K)] with u p
  rw [eq] at p
  have h : r.see (View.copies {a,b} (id : J → J)) 1 u =
      r.real (Layout.wire a b J) (wire J K) u := congrArg (WithBot.unbotD 0) p
  exact h

theorem see_two (a b : Plane) (J : Type) [Finite J] [Nonempty J] {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in G, |r.see (View.copies {a,b} (id : J → J)) 1 u - ‖a-b‖ * log (Nat.card J)| ≤ δ := by
  filter_upwards [r.see_two_money hv a b J, r.wired a b J hd] with u p q
  rw [p]
  rw [r.on_id] at q
  simpa only [fee,id_eq,dist_eq_norm] using q

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
