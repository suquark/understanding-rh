module
public import RH.Prices.Compatibility.H17Add
import RH.Tensor.Cost.Sum
import RH.Finite.SumDepth
import RH.Geometry.Sharing.Lanes.PaperDemand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The blocks with i copies of T and n−i of U are sums of local permutations.
A binary word indicates exactly which factors are T. Combining the n+1
blocks only charges the old fee once per level of the binary tree. -/
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Desk
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open Certified Filter
open Setting Real
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] (d : Desk K) (Z : Kit K)
    {δ : ℝ} (v : d.s) {X : Type} [Finite X] {I : Type} [Finite I]



private lemma powers (T : Obj K Plane) (ht : T ≠ 0) (n : ℕ) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, |a.P v (T^n) - (n:ℝ)*a.P v T| ≤ ((n:ℝ)+1)*δ := by
  induction n with
  | zero => simpa using d.normalized Z v hd
  | succ n ih =>
    filter_upwards [ih,d.product Z v _ _ (pow_ne_zero n ht) ht hd] with a x y
    rw [pow_succ,Nat.cast_succ]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp x).1,(abs_le.mp y).1],
      by linarith only [(abs_le.mp x).2,(abs_le.mp y).2]⟩

private lemma plus {L : Layout Plane X} {T U : X → K}
    {r : d.PageData Z → ℝ}
    (left : T ≠ 0 → ∀ᶠ a in d.requests Z, a.P v (ticket L T) ≤ r a)
    (right : U ≠ 0 → ∀ᶠ a in d.requests Z, a.P v (ticket L U) ≤ r a)
    (nz : T + U ≠ 0) :
    ∀ᶠ a in d.requests Z, a.P v (ticket L (T+U)) ≤ r a + d.M + 1 := by
  have grow (a : d.PageData Z) : r a ≤ r a+d.M+1 :=
    by linarith only [Nat.cast_nonneg (α:=ℝ) d.M]
  by_cases ht : T = 0
  · rw [ht,zero_add] at nz ⊢
    exact (right nz).mono fun a z => z.trans (grow a)
  by_cases hu : U = 0
  · rw [hu,add_zero] at nz ⊢
    exact (left nz).mono fun a z => z.trans (grow a)
  filter_upwards [left ht,right hu,d.add Z v L ht hu nz one_pos] with a t u both
  exact both.trans (by gcongr; exact max_le t u)


/-- Every group has the same bit attached to each input factor.
The two prices on the right are independent of the number of ones. -/
private lemma block_bound
    (g : I → Plane) (L : Layout Plane X) (sub : L.supp ⊆ Set.range g) (w : Bool → X → K)
    (ht : w true ≠ 0) (hu : w false ≠ 0) {n : ℕ} (r : Fin (n+1))
    (live : binaryPart w r ≠ 0) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, a.P v (ticket (L.pow n) (binaryPart w r)) ≤
      (n:ℝ)*max (a.P v (ticket L (w true) * (Raw.label K g Bool).obj))
        (a.P v (ticket L (w false) * (Raw.label K g Bool).obj)) + (n+4 : ℝ)*δ := by
  let i := r.val
  let bit := (Raw.label K g Bool).obj
  let T := ticket L (w true) * bit
  let U := ticket L (w false) * bit
  have hi : i ≤ n := Nat.le_of_lt_succ r.isLt
  have hb : bit ≠ 0 := Raw.label_ne K g _
  have x : T ≠ 0 := mul_ne_zero (Raw.obj_ne.mpr ht) hb
  have y : U ≠ 0 := mul_ne_zero (Raw.obj_ne.mpr hu) hb
  obtain ⟨pure,eq⟩ := BinaryWords.restrict L g sub w r
  have nz := mul_ne_zero (pow_ne_zero i x) (pow_ne_zero (n-i) y)
  have tag := BinaryWords.tagged L g w r
  let A := BinaryWords.source L g w r
  let := Fintype.ofFinite A.X
  have act := d.kernel Z v (Raw.obj_ne.mp (ne_of_eq_of_ne tag.symm nz)) live
    (pure.hom (Int.castRingHom K)) (fun i => v.val.int_le_one (BinaryWords.entry L g r i))
    (fun j => by simpa only [finsum_eq_sum_of_fintype,Int.coe_castRingHom] using eq j) hd
  filter_upwards [act, d.product Z v _ _ (pow_ne_zero i x) (pow_ne_zero (n-i) y) hd,
    d.powers Z v _ x i hd, d.powers Z v _ y (n-i) hd] with a bound mul px py
  apply bound.trans
  apply (congrArg (fun z => a.P v z + δ) tag.symm).le.trans
  change a.P v (T^i * U^(n-i)) + δ ≤ (n:ℝ)*max (a.P v T) (a.P v U) + (n+4 : ℝ)*δ
  have p := mul_le_mul_of_nonneg_left
    (le_max_left (a.P v T) (a.P v U)) (Nat.cast_nonneg (α:=ℝ) i)
  have q := mul_le_mul_of_nonneg_left
    (le_max_right (a.P v T) (a.P v U)) (Nat.cast_nonneg (α:=ℝ) (n-i))
  have py' := (abs_le.mp py).2
  rw [Nat.cast_sub hi] at q py'
  linarith only [p,q,(abs_le.mp mul).2,(abs_le.mp px).2,py']

public theorem binary (g : I → Plane) (sd : ∀ i, g i ∈ d.S) (L : Layout Plane X)
    (hl : L.supp ⊆ Set.range g) {T U : X → K} (ht : T ≠ 0) (hu : U ≠ 0) (nz : T + U ≠ 0)
    (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, a.P v (ticket L (T+U)) ≤
      max (a.P v (ticket L T)) (a.P v (ticket L U)) + a.H ((Raw.label K g Bool).obj) + δ := by
  let A := (d.M:ℝ)+1
  let q := ⌈2*A/δ⌉₊
  -- Use the same integer test as the tensor comparison.  The n+1
  -- coefficients occupy at most 2^b leaves; unused leaves carry zero.
  let b := firstPower q 1 1
  let n := b*q
  let η := δ/18
  have he : 0 < η := by unfold η; positivity
  have hq : 0 < q := Nat.ceil_pos.mpr (by unfold A; positivity)
  have hb : 0 < b := Nat.succ_pos _
  have hn : 0 < n := Nat.mul_pos hb hq
  have count : Fintype.card (Fin (n+1)) ≤ 2^b := by
    have t := ((firstPower_le (D:=q) (t:=1) (p:=1) one_pos).mp (le_refl b)).2
    simpa [n] using t
  have small : (b:ℝ)*A ≤ n*δ/2 := by
    have big : 2*A ≤ q*δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
    unfold n
    push_cast
    linarith only [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α:=ℝ) b)]
  let bit := (Raw.label K g Bool).obj
  let r (a : d.PageData Z) :=
    (n:ℝ)*max (a.P v (ticket L T * bit)) (a.P v (ticket L U * bit)) + ((n:ℝ)+4)*η
  let w (b : Bool) := if b then T else U
  have add : (∑ b, w b) = T+U := by simp [w]
  have eq : ∑ i, binaryPart w i = tpow (T+U) n := by
    rw [← add]
    exact funext fun x => by simpa only [Finset.sum_apply] using (sum_parts w n x).symm
  let P (k : ℕ) (t : (Fin n → X) → K) := t ≠ 0 → ∀ᶠ a in d.requests Z,
    a.P v (ticket (L.pow n) t) ≤ r a + k*A
  have step (k : ℕ) (t u) (x : P k t) (y : P k u) : P (k+1) (t+u) := by
    intro nz
    filter_upwards [d.plus Z v x y nz] with a le
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact le.trans_eq (add_assoc _ _ _)
  have cap (i : Fin (n+1)) : P 0 (binaryPart w i) := by
    intro h
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact d.block_bound Z v g L hl w ht hu i h he
  have sum := (OAI.NumberTheory.sum_depth P step (binaryPart w) count
    (fun h => (h rfl).elim) cap) (eq.symm ▸ tpow_ne_zero nz n)
  have power : ticket (L.pow n) (tpow (T+U) n) = ticket L (T+U) ^ n :=
    (Raw.of L (T+U)).power_obj n
  rw [eq,power] at sum
  have hb : bit ≠ 0 := Raw.label_ne K g _
  have cover : (Layout.shared g Bool).supp ⊆ d.S :=
    (Layout.supp_pi _).trans <| Set.iUnion_subset fun j =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (sd j))
  have bneq : shared I Bool K ≠ 0 := Raw.obj_ne.mp hb
  have up := d.limited Z v (Layout.shared g Bool) bneq
    (by intro j; unfold shared; split <;> simp) he
  filter_upwards [sum,d.powers Z v (ticket L (T+U)) (Raw.obj_ne.mpr nz) n he,up,
    d.product Z v (ticket L T) bit (Raw.obj_ne.mpr ht) hb he,
    d.product Z v (ticket L U) bit (Raw.obj_ne.mpr hu) hb he] with a total y pay px py
  rw [d.fixed_ticket _ cover] at pay
  change a.P v bit ≤ a.H bit + η at pay
  have pair : max (a.P v (ticket L T * bit)) (a.P v (ticket L U * bit)) ≤
      max (a.P v (ticket L T)) (a.P v (ticket L U)) + a.H bit + 2*η := by
    apply max_le
    · linarith only [(abs_le.mp px).2,pay,le_max_left (a.P v (ticket L T)) (a.P v (ticket L U))]
    · linarith only [(abs_le.mp py).2,pay,le_max_right (a.P v (ticket L T)) (a.P v (ticket L U))]
  have err := (abs_le.mp y).1
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  change _ ≤ r a + (b:ℝ)*A at total
  unfold r at total
  have upper := mul_le_mul_of_nonneg_left pair (Nat.cast_nonneg (α:=ℝ) n)
  unfold η at total err upper
  unfold bit at total upper
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  linarith only [total,err,small,upper,mul_le_mul_of_nonneg_right nn hd.le]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Desk
end
