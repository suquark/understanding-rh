module
public import RH.Prices.Places.Family.JHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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
namespace Heat
variable {a : ℝ} (uv : IsNonarchimedean v) (ha : 0 < a)
variable (r : Family G v (id : Plane → Plane))

lemma originals (s : Finset Plane) (A : Type) [Finite A] [Nonempty A] (hs : s.Nonempty)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in G, read (r.val u) ((Layout.shared (Subtype.val : s → Plane) A).map (a⁻¹ • ·))
      (shared s A K) ≤ ↑(Flat.width (s.image (a⁻¹ • ·)) * log (Nat.card A) + δ) := by
  let t := s.image (a⁻¹ • ·)
  let g : s → Plane := (a⁻¹ • ·) ∘ Subtype.val
  let j : s → ↥t := fun i => ⟨g i,Finset.mem_image_of_mem _ i.property⟩
  let L := Layout.shared (Subtype.val : t → Plane) A
  let M := Layout.shared g A
  let := Fintype.ofFinite A
  let : Nonempty (↥s) := hs.to_subtype
  let : Nonempty (↥t) := (hs.image _).to_subtype
  have hf : (L.prod M).Local M (fun x k => x.1 (j k)) :=
    fun _ _ _ e k u => e.1 (j k) u
  have move : ∀ᶠ u in G, read (r.val u) M (shared s A K) ≤ read (r.val u) L (shared t A K) := by
    refine r.laws.contract (Layout.pure_eq hf (L.local_snd M)) ?_ ?_
    · intro i; split <;> simp
    · intro y
      rw [Layout.sum_shared_mul]
      simpa using (Layout.sum_shared_mul
        (fun z : s → A => if z = y then (1 : K) else 0))
  have eg : (Layout.shared (Subtype.val : s → Plane) A).map (a⁻¹ • ·) = M := by
    simp [M,Layout.shared,g]
  rw [eg]
  filter_upwards [move,r.laws.label t A (hs.image _) δ hd] with u e k
  exact e.trans k

include ha in
lemma label (s : Finset Plane) (A : Type) [Finite A] [Nonempty A] (hs : s.Nonempty)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ u in G, read (rate r a u) (Layout.shared (Subtype.val : s → Plane) A)
      (shared s A K) ≤ ↑(Flat.width s * log (Nat.card A) + δ) := by
  have ne : shared s A K ≠ 0 := by
    obtain ⟨x⟩ := ‹Nonempty A›
    exact Function.ne_iff.mpr ⟨fun _ => x,by simp [shared]⟩
  filter_upwards [originals (a:=a) r s A hs (div_pos hd ha)] with u e
  rw [read_of _ ne,WithBot.coe_le_coe] at e ⊢
  have k := mul_le_mul_of_nonneg_left e ha.le
  rw [mul_add,mul_div_cancel₀ _ ha.ne',←mul_assoc,←width ha s] at k
  exact k

end Heat
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
