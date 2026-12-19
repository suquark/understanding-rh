module
public import RH.Prices.Places.Family.JPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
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
namespace Family
variable (r : Family G v (id : Plane → Plane))
variable {J Y : Type} [Finite Y]

lemma pin_cost (L : Layout J Y) (T : Y → K) (nz : T ≠ 0)
    :
    ∃ C : ℝ, ∀ z : Plane, ∀ᶠ w in G, r.real (L.map (fun _ => z)) T w ≤ C := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nz
  let := Fintype.ofFinite Y
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => v (T j)) ⟨k,Finset.mem_univ _⟩
  have pi := (v.pos hk).trans_le (hi k (Finset.mem_univ _))
  have ni : T i ≠ 0 := (v.pos_iff.mp pi)
  refine ⟨log (v (T i)), fun z => ?_⟩
  let A := Layout.subsingle Plane Unit
  let B := L.map (fun _ => z)
  let U : Unit → K := fun _ => T i
  have nu : U ≠ 0 := Function.ne_iff.mpr ⟨(),ni⟩
  have pure : (A.prod B).Pure (fun j => T j.2 / T i) := by
    apply Layout.At.pure (s:=z)
    intro i j e
    change (A.rel z i.1 j.1) ∧ B.rel z i.2 j.2 at e
    have e' := e.2
    change (L.map (fun _ => z)).rel z i.2 j.2 at e'
    rw [Layout.map_const] at e'
    dsimp
    rw [e' rfl]
  filter_upwards [r.laws.contract (T:=U) (U:=T) pure (fun j => by
      rw [map_div₀]
      exact (div_le_one pi).mpr (hi _ (Finset.mem_univ _))) (by simp [U,mul_div_cancel₀ _ ni]),
    r.laws.scalar _ ni] with w a b
  change r.val w (Live.of A U nu) = _ at b
  rw [read_of B nz,read_of A nu,b,WithBot.coe_le_coe] at a
  rwa [r.on_live _ _ nz]

lemma shift_bound (L : Layout Plane Y) (T : Y → K) (nz : T ≠ 0)
    (z : Plane) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ u in G, r.real (L.map (· + z)) T u ≤ r.real L T u + ε := by
  obtain ⟨C,hC⟩ := r.pin_cost L T nz
  obtain ⟨D,hD⟩ := r.bounded (L.map (fun x => (2:ℝ) • x)) nz
  obtain ⟨B,hB⟩ := r.bounded L nz
  let M := |C| + |D| + 2 * |B| + 1
  have hM : 0 < M := by unfold M; positivity
  let a := min (1/2) (ε/2 / M)
  have ha : 0 < a := by unfold a; positivity
  have hs : a*M ≤ ε/2 := (le_div_iff₀ hM).mp (min_le_right ..)
  have ht : 2*a ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨by positivity,by linarith [show a ≤ 1/2 from min_le_left ..]⟩
  let p := fun x : Plane => (2:ℝ) • x
  let q := fun _ : Plane => a⁻¹ • z
  let h := (1-(1/2:ℝ)) • p + (1/2:ℝ) • q
  have e : (1-2*a) • (id : Plane → Plane) + (2*a) • h = (· + z) := by
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,h,p,q,id_eq]
    calc
      _ = x + a • a⁻¹ • z := by module
      _ = x + z := by rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  filter_upwards [hC (a⁻¹ • z),hD,hB,
    r.convexWithin L T nz p q (t:=1/2) (by constructor <;> norm_num) (by norm_num : (0:ℝ)<1/2),
    r.convexWithin L T nz id h ht (half_pos pos)] with u c d b mid le
  rw [e,Layout.map_id] at le
  rw [r.on_id] at d b
  have lin : r.real (L.map h) T u ≤ |D| / 2 + |C| / 2 + 1/2 := by
    change r.real (L.map q) T u ≤ C at c
    change |r.real (L.map p) T u| ≤ D at d
    unfold h
    linarith only [mid, (abs_le.mp d).2,c,le_abs_self D,le_abs_self C]
  have low : -|B| ≤ r.real L T u := by linarith [(abs_le.mp b).1,le_abs_self B]
  refine le.trans ?_
  unfold M at hs
  linarith only [hs,mul_le_mul_of_nonneg_left lin ha.le,mul_le_mul_of_nonneg_left low ha.le]

theorem shifted (L : Layout Plane Y) (T : Y → K) (nz : T ≠ 0)
    (z : Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in G, |r.real (L.map (· + z)) T u - r.real L T u| ≤ δ := by
  filter_upwards [r.shift_bound L T nz z δ hd, r.shift_bound (L.map (· + z)) T nz (-z) δ hd] with u a b
  rw [← Layout.map_comp, show (· + (-z)) ∘ (· + z) = id by ext; simp,Layout.map_id] at b
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr a,sub_le_iff_le_add'.mpr b⟩

end Family
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
