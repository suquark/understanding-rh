-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Wires.FireMix
public import RH.Coefficients.Wires.FireBranch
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

attribute [local implicit_reducible] addRows addTaps model
variable {I : Type} [Fintype Y] [Finite I] (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1) (t : ℝ)
/-! ## Model translation -/

variable (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

/- The total row degree equals the total tap degree on support.
We allow an arbitrary unit of measurement. -/
private lemma read_model_support (l : Unit) (d : Deg Y I)
    (hd : (model r a A).plain j₀ l d ≠ 0) (b : ℝ) :
    Finsupp.weight (fun _ => b) d.1 = Finsupp.weight (fun _ => b) d.2 := by
  let T := model r a A
  apply sub_eq_zero.mp
  refine (plain_face j₀ T (fun _ => b) (fun _ => b) T.tap ?_ l d).weight_zero hd
  exact fun _ i => plain_face_lin j₀ _ (A i) (f := id) (fun _ => rfl)

private lemma read_score_translation (s : Pair) (l : Unit) (d : Deg Y I)
    (hd : (model r a A).plain j₀ l d ≠ 0) :
    (model (fun y => r y + s) (fun i => a i + s) A).score t d =
      (model r a A).score t d := by
  have h := read_model_support j₀ r a A l d hd s.b
  simp only [Finsupp.weight_apply, nsmul_eq_mul] at h
  simp only [score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, model, Pair.add_b, mul_add,
    Finsupp.sum_add]
  rw [h, add_sub_add_right_eq_sub]

include hnv hj₀
lemma fire_model_translate (s : Pair) :
    (model (fun y => r y + s) (fun i => a i + s) A).fire P j₀ t =
      (model r a A).fire P j₀ t := by
  -- First translate in space alone.
  let f (p : Pair) : Pair := ⟨p.site + s.site, p.b⟩
  let U := model (f ∘ r) (f ∘ a) A
  have hu : U.fire P j₀ t = (model r a A).fire P j₀ t := by
    rw [← grid_fire, ← grid_fire, PriceDescent.Window.Family.graded, PriceDescent.Window.Family.graded, Panel.matchRows]
    let W := (model r a A).grid j₀ t
    constructor <;> rintro ⟨⟨n,d⟩,hn,hd⟩ ε he <;>
      have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    · refine ⟨{⟨⟨n,d⟩,hn,hd⟩},?_⟩
      filter_upwards [Graded.hot_shift P hnv W n d s.site (mul_pos he hp)] with u hu
      refine ⟨_,Finset.mem_singleton_self _,?_⟩
      simp only [PriceDescent.Window.Family.grade,add_zero]
      rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      exact (add_le_add_left (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hu).1) (W.score d)).trans_eq
        (add_right_comm _ _ _)
    · refine ⟨{⟨⟨n,d⟩,hn,hd⟩},?_⟩
      filter_upwards [Graded.hot_shift P hnv W n d s.site (mul_pos he hp)] with u hu
      refine ⟨_,Finset.mem_singleton_self _,?_⟩
      simp only [PriceDescent.Window.Family.grade,add_zero]
      rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      exact (add_le_add_left (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hu).2) (W.score d)).trans_eq
        (add_right_comm _ _ _)
  rw [← hu]
  -- Now translate intercepts; costs agree since scores agree on support.
  apply le_antisymm
  · refine fire_le_copy P j₀ hnv hj₀ t _ _ id le_rfl (fun _ _ _ => id) (fun _ _ => rfl) ?_
    exact fun l d hd => (read_score_translation j₀ t r a A s l d (by simpa [plain,plain] using! hd)).le
  · refine fire_le_copy P j₀ hnv hj₀ t _ _ id le_rfl (fun _ _ _ => id) (fun _ _ => rfl) ?_
    exact fun l d hd => (read_score_translation j₀ t r a A s l d (by simpa [plain,plain] using! hd)).ge

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
