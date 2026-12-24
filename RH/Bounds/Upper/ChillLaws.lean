-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.Upper.ChillRead
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit
open Window
variable {K : Subfield ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {X Y : Type} [Finite X] [Finite Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U : X → 𝓞 ℚ} {δ : ℝ}

namespace Sheet
variable (b : Sheet K p)

lemma times (x y : Live (ZMod p) Plane) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ u in Probe.series b.Z,
      |b.price n u (x*y) - (b.price n u x + b.price n u y)| ≤ δ := by
  obtain ⟨r,h,rfl⟩ := Live.exists_raw x
  obtain ⟨s,k,rfl⟩ := Live.exists_raw y
  rw [Live.of_mul]
  have eq := read_mul b.ρ r.val s.val
  have e : b.j ∘ tmul (rep ∘ r.val) (rep ∘ s.val) =
       tmul (b.j ∘ rep ∘ r.val) (b.j ∘ rep ∘ s.val) := by ext; simp [tmul]
  filter_upwards [b.alongside (L:=r.lay.prod s.lay) (Live.prod_ne h k) eq hd] with n a
  filter_upwards [a,(b.heat n).product r.lay s.lay (faithful b.j (b.rep_ne h))
    (faithful b.j (b.rep_ne k))] with u ha he
  simp only [Family.on_id] at he
  rw [pay,e,he] at ha
  rwa [b.price_of _ _ h,b.price_of _ _ k]

lemma respect {x y : Live (ZMod p) Plane} (r : PriceDescent.Kernel Plane (trivAV (ZMod p)) x y)
    (hd : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ᶠ u in Probe.series b.Z,
      b.price n u y ≤ b.price n u x + δ := by
  obtain ⟨A,B,T,U,ht,hu,c,pure,_,eq⟩ := r
  obtain ⟨g,hg,rfl⟩ := pure_lift b.ρ pure
  let V := fun y => ∑ x, rep (T x) * g (x,y)
  have lift : b.ρ ∘ V = U := by ext; simp [V,eq]
  have nv := faithful b.j (b.lifted (T:=V) (by rwa [lift]))
  have nt := faithful b.j (b.rep_ne ht)
  filter_upwards [b.alongside (L:=B) hu lift hd] with n a
  have law := (b.heat n).exact.kernel (.intro A B (b.j ∘ rep ∘ T) (b.j ∘ V) nt nv (b.j ∘ g)
    (hg.hom b.j) (fun i => Heat.heated _ _ (integral b.j b.v _)) (by intro y; simp [V]))
  filter_upwards [a,law] with u h k
  rw [pay,(b.heat n).on_live _ _ nv] at h
  rw [b.price_of _ _ ht,pay,(b.heat n).on_live _ _ nt]
  exact (sub_le_iff_le_add'.mp (abs_le.mp h).2).trans (add_le_add k le_rfl)

lemma binary {x y z : Live (ZMod p) Plane} {c : ℝ}
    (r : SumRow (ZMod p) Flat.width x y z c) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ u in Probe.series b.Z,
      b.price n u x ≤ max (b.price n u y) (b.price n u z) + c + δ := by
  obtain ⟨s,hs,L,sub,T,U,ht,hu,ns⟩ := r
  have eq : b.ρ ∘ (rep ∘ T + rep ∘ U) = T + U := by ext; simp
  filter_upwards [b.alongside (L:=L) ns eq (half_pos hd)] with n h
  filter_upwards [h,b.add n s hs sub (b.rep_ne ht) (b.rep_ne hu)
    (b.lifted (by rwa [eq])) (half_pos hd)] with u e h
  rw [b.price_of _ _ ht,b.price_of _ _ hu]
  linarith only [h,(abs_le.mp e).2]

lemma within {P : (Live (ZMod p) Plane → ℝ) → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∀ᶠ u in Probe.series b.Z, P (b.price n u)) :
    ∀ᶠ z in b.source, P (b.measured z) := by
  simpa only [source,eventually_bind,eventually_map,measured] using h

end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
