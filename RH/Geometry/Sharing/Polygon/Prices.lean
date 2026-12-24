module
public import RH.Geometry.Sharing.Polygon.Integer
public import RH.Coefficients.Wires.FireView
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope PriceDescent Window
open Filter Topology Real
open scoped Classical RealInnerProductSpace
namespace PlanarPrice

variable {E F K : Type} [Field K] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (P : PPrice K G)
    {V : View Plane E} {W : View Plane F} {T : E → K} {U : F → K}
    {s : Finset Plane}

omit [Finite F] in
theorem before {A : Layout Plane E} {B : Layout Plane F} {R : Subring K}
    (f : A.IRes R T B U) (hu : U ≠ 0) : T ≠ 0 := by
  let := Fintype.ofFinite E
  obtain ⟨_,_,eq⟩ := Layout.ires_iff.mp f
  exact fun e => hu (funext fun x => by simp [eq x,e])

omit [Finite F] in
theorem live {R : Subring K} (f : V.IRes R T W U) (hu : W.expand U ≠ 0) :
    V.expand T ≠ 0 := before f hu

theorem both (ht : V.expand T ≠ 0) (hu : W.expand U ≠ 0) :
    (V.prod W).expand (tmul T U) ≠ 0 := by
  have h : (V.layout.prod W.layout).view.comap (Prod.map V.encode W.encode) =
      V.prod W := by ext; simp
  apply before (View.ires_of_expand (⊤ : Subring K) _ _ _ h.le)
  rw [View.push_tmul]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu
  exact fun e => (mul_ne_zero hx hy) (congrFun e (x,y))

theorem price_prod (ht : V.expand T ≠ 0) (hu : W.expand U ≠ 0) :
    ∀ᶠ w in G, P.seen (V.prod W) (tmul T U) w = P.seen V T w + P.seen W U w := by
  filter_upwards [P.view_prod (trivAV_ultra K) V W T U] with w h
  rwa [P.view_live _ _ ht,P.view_live _ _ hu,P.view_live _ _ (both ht hu),
    ←WithBot.coe_add, WithBot.coe_eq_coe] at h

theorem price_mono (f : V.IRes (Family.disc (trivAV_ultra K)) T W U) (hu : W.expand U ≠ 0) :
    ∀ᶠ w in G, P.seen W U w ≤ P.seen V T w := by
  filter_upwards [P.view_ires (trivAV_ultra K) f] with w h
  rwa [P.view_live _ _ hu,P.view_live _ _ (live f hu),WithBot.coe_le_coe] at h

theorem encode {b : E → Prop} {l : F → E} (inj : Function.Injective l)
    (cond : ∀ x, b x ↔ x ∈ Set.range l) (read : W ≤ V.comap l)
    (eq : ∀ y, T (l y) = U y) :
    V.IRes (Family.disc (trivAV_ultra K)) (select T b) W U := by
  have e : select T b = View.push l U := by
    funext x
    by_cases h : x ∈ Set.range l
    · obtain ⟨y,rfl⟩ := h
      rw [View.push_injective _ inj,select,ite_eq_left ((cond _).mpr (Set.mem_range_self _)),eq]
    rw [View.push_of_notMem _ _ h,select,ite_eq_right (mt (cond _).mp h)]
  rw [e]
  exact View.ires_of_push _ _ l read

theorem wire (cal : P.Calibrated) (a b : Plane) (X : Type) [Finite X] [Nonempty X] {δ : ℝ}
    (hd : 0 < δ) :
    ∀ᶠ w in G, |tprice P {a,b} X w - dist a b * log (Nat.card X)| ≤ δ := by
  filter_upwards [P.see_two_money (trivAV_ultra K) a b X,P.wired a b X hd] with w h m
  change |P.see _ _ _ - _| ≤ _
  rw [h]
  unfold Family.money at m
  rw [Layout.map_id, show P.length = fun _ => dist from cal] at m
  exact m

theorem one_letter (hs : s.Nonempty) : ∀ᶠ w in G, tprice P s (Fin 1) w = 0 := by
  let W := letter s (Fin 1)
  have id : W.prod W = W.comap (fun p : Fin 1 × Fin 1 => p.1) := by
    ext i x y
    rw [Subsingleton.elim y x]
    exact iff_of_true (View.refl ..) (View.refl ..)
  let e := Equiv.prodUnique (Fin 1) (Fin 1)
  have h := letter_live K (Fin 1) hs
  filter_upwards [price_prod P h h,
    P.view_equiv (trivAV_ultra K) (T:=tmul (1 : Fin 1 → K) (1:Fin 1 → K)) (U:=(1:Fin 1 → K))
      (V:=W.prod W) (W:=W) e id.symm (fun x => by simp [tmul])] with w p q
  rw [P.view_live _ _ h,P.view_live _ _ (both h h),WithBot.coe_eq_coe] at q
  unfold tprice
  exact add_left_cancel ((p.symm.trans q).trans (add_zero _).symm)

end PlanarPrice
end
