module
public import RH.Prices.Places.Sampling.JEdge
public import RH.Prices.Requests.Coupled
public import RH.Prices.Joint.Cut
public import RH.Prices.Rules.Movement
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open Certified.Kit.LocalSheet
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {X : I → Plane}

structure Family (G : Filter Ω) (v : AbsoluteValue K ℝ) (X : I → Plane) where
  val : Ω → Live K Plane → ℝ
  exact : Local G Flat.width v val
  bounds : Bounds G Flat.width v val
  channelNear (a b : Plane) (J : Type) [Finite J] [Nonempty J] (δ : ℝ) :
    0 < δ → ∀ᶠ u in G, |val u (link K a b J) - dist a b * log (Nat.card J)| ≤ δ

namespace Family
variable (r : Family G v X)
variable {A Y R : Type} [Finite Y] [Finite R]

theorem laws : Ground G Flat.width v r.val := ⟨r.bounds,r.exact⟩

abbrev money (L : Layout I Y) (T : Y → K) (w : Ω) : ℝ :=
  (read (r.val w) (L.map X) T).unbotD 0

lemma cost (L : Layout I Y) (T : Y → K) (ht : T ≠ 0) (w : Ω) :
    read (r.val w) (L.map X) T = ↑(r.money L T w) := by
  unfold money
  rw [read_of _ ht,WithBot.unbotD_coe]

lemma amount (L : Layout I Y) (T : Y → K) (ht : T ≠ 0) (w : Ω) :
    r.money L T w = r.val w (Live.of (L.map X) T ht) := by
  unfold money
  rw [read_of _ ht,WithBot.unbotD_coe]

def fee (X : I → Plane) (a b : I) := dist (X a) (X b)
lemma self (a : I) : fee X a a = 0 := dist_self _
lemma comm (a b : I) : fee X a b = fee X b a := dist_comm _ _

lemma comap [Finite A] (L : Layout I A) (e : Y ≃ A) (T : Y → K) (w) :
    r.money (L.comap e) T w = r.money L (T ∘ e.symm) w := by
  by_cases h : T = 0
  · simp [h,money]
  have ne : T ∘ e.symm ≠ 0 := fun z => h (by ext i; simpa using congrFun z (e i))
  rw [r.amount _ _ h,r.amount _ _ ne]
  apply congrArg (r.val w)
  apply Subtype.ext
  change (Raw.of ((L.comap e).map X) T).obj = (Raw.of (L.map X) (T ∘ e.symm)).obj
  rw [Layout.map_comap]
  exact Raw.obj_eq.mpr (.inl ⟨e,fun _ _ _ a => a,
    fun x => by change T x = T (e.symm (e x)); simp⟩)

lemma product (L : Layout I Y) (M : Layout I R) {T : Y → K} {U : R → K}
    (nt : T ≠ 0) (nu : U ≠ 0) : ∀ᶠ w in G,
    r.money (L.prod M) (tmul T U) w = r.money L T w + r.money M U w := by
  filter_upwards [r.exact.mul (Live.of (L.map X) T nt) (Live.of (M.map X) U nu)] with w h
  rw [r.amount _ _ (Live.prod_ne nt nu),r.amount _ _ nt,r.amount _ _ nu,Layout.map_prod,
    ←Live.of_mul _ _ nt nu,h]

lemma wired (a b : I) (J : Type) [Finite J] [Nonempty J] {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, |r.money (Layout.wire a b J) (wire J K) w - fee X a b * log (Nat.card J)| ≤ δ := by
  filter_upwards [r.channelNear (X a) (X b) J δ hd] with w h
  rw [r.amount _ _ (wires_ne K _)]
  simpa only [fee,Layout.wire,Layout.map_prod,Layout.map_atom] using
    (show |r.val w (Live.of (Layout.wire (X a) (X b) J) (wire J K) (wires_ne K J))
      - dist (X a) (X b) * log (Nat.card J)| ≤ δ from h)

lemma power (L : Layout I Y) {T : Y → K} (ht : T ≠ 0) (n : ℕ) :
    ∀ᶠ w in G, r.money (L.pow n) (tpow T n) w = n*r.money L T w := by
  filter_upwards [r.laws.times (Live.of (L.map X) T ht) n] with w h
  rw [r.amount _ _ (tpow_ne_zero ht n),r.amount _ _ ht,← show (L.map X).pow n = (L.pow n).map X
      from (Layout.map_pi ..).symm,← Live.of_pow _ _ ht,h]

lemma bounded (L : Layout I Y) {T : Y → K} (ht : T ≠ 0) :
    ∃ c : ℝ, ∀ᶠ w in G, |r.money L T w| ≤ c := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  let M := Layout.subsingle Plane Unit
  have h : M.Local (L.map X) (fun _ => i) := fun j _ _ _ => (L.map X).refl j i
  obtain ⟨c,up⟩ := r.bounds.bounded (Live.of (L.map X) T ht)
  refine ⟨max c (-(log (v (T i)))),?_⟩
  filter_upwards [up,r.laws.pull T h,r.bounds.scalar _ hi] with w a b e
  rw [read_of _ (Function.ne_iff.mpr ⟨(),hi⟩),read_of _ ht,WithBot.coe_le_coe] at b
  rw [r.amount _ _ ht,abs_le]
  change r.val w (scalar Plane hi) ≤ _ at b
  rw [e] at b
  exact ⟨neg_le.mp ((neg_le_neg b).trans (le_max_right ..)),a.trans (le_max_left ..)⟩

end Family
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
