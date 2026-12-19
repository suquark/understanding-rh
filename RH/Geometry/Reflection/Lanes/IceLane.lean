import RH.Geometry.Reflection.Lanes.GateAmount
import RH.Geometry.Reflection.Twist.TwistLimit
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real Equiv
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

lemma score_mul_le (x y : Obj K Plane) :
    ∀ᶠ u in G, J.score u (x*y) ≤ J.score u x + J.score u y := by
  by_cases hx : x = 0
  · simpa [hx] using J.score_nn y
  by_cases hy : y = 0
  · simpa [hy] using J.score_nn x
  exact (J.score_mul hx hy).mono (fun _ h => h.le)

lemma score_unit : ∀ᶠ u in G, J.score u 1 = 0 := by
  filter_upwards [J.laws.unit] with u e
  rw [J.score_pos u one_ne_zero]
  change J.val u 1 / log 2 = 0
  rw [e,zero_div]

lemma score_header (s : Finset Plane) (hs : s.Nonempty) (A : Type) [Finite A] [Nonempty A] :
    ∀ᶠ u in G, J.score u (Raw.label K (Subtype.val : ↥s → Plane) A).obj = Flat.width s * bits A := by
  filter_upwards [J.exact_header A s hs] with u h
  rw [J.score_pos u (Raw.label_ne K (Subtype.val : ↥s → Plane) A)]
  change J.val u (Ice.header K s A) / log 2 = _
  rw [h,bits,logb,mul_div_assoc]

variable {N I : Type} {S : Finset Plane} [Fintype N] [Finite I]

def cost (a : Ω) (pr : I → Perm N) (x : Obj K (Pages S)) : ℝ :=
  if x = 0 then 0 else J.score a (twist pr (Quotient.out x)) - Flat.width S * bits I

def perLane (a : Ω) (n : ℕ) (x : Obj K (Pages S)) :=
  cost J a (full (Fin n)) x / n

variable (pr : I → Perm N)

@[simp] lemma cost_zero (a : Ω) : cost J a pr (0 : Obj K (Pages S)) = 0 := ite_eq_left rfl

variable [Nonempty ↥S]

lemma cost_eq {U : Raw K (Pages S)} (h : U.obj ≠ 0) :
    ∀ᶠ a in G, cost J a pr U.obj = J.score a (twist pr U) - Flat.width S * bits I := by
  have hout : (Quotient.out U.obj).obj = U.obj := Quotient.out_eq _
  filter_upwards [J.score_res (twist_res pr (U:=Quotient.out U.obj) (V:=U) (by rw [hout])),
    J.score_res (twist_res pr (U:=U) (V:=Quotient.out U.obj) (by rw [hout]))] with u l r
  rw [cost,ite_eq_right h,le_antisymm r l]

variable [Nonempty I]

lemma cost_one : ∀ᶠ a in G, cost J a pr (1 : Obj K (Pages S)) = 0 := by
  filter_upwards [cost_eq J pr (U:=Raw.one K (Pages S)) one_ne_zero,
    score_header J S (Finset.nonempty_coe_sort.mp inferInstance) I] with u h a
  rw [← Raw.one_obj,h,twist_one]
  exact sub_eq_zero.mpr a

omit [Nonempty I] in
lemma res_ne {x y : Obj K (Pages S)} (h : x.Res y) (hy : y ≠ 0) :
    ∀ᶠ a in G, cost J a pr y ≤ cost J a pr x := by
  obtain ⟨U,rfl⟩ := x.exists_rep
  obtain ⟨V,rfl⟩ := y.exists_rep
  filter_upwards [cost_eq J pr hy,cost_eq J pr (h.ne hy),J.score_res (twist_res pr h)] with u a b c
  rw [a,b]
  exact sub_le_sub_right c _

lemma cost_nonneg (x : Obj K (Pages S)) : ∀ᶠ a in G, 0 ≤ cost J a pr x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  filter_upwards [cost_one J pr (S:=S),res_ne J pr (Obj.Res.one hx) one_ne_zero] with u e h
  exact e.ge.trans h

lemma cost_res {x y : Obj K (Pages S)} (h : x.Res y) :
    ∀ᶠ a in G, cost J a pr y ≤ cost J a pr x := by
  obtain rfl | hy := eq_or_ne y 0
  · simpa using cost_nonneg J pr x
  exact res_ne J pr h hy

end LocalMirror.IceLane
end
