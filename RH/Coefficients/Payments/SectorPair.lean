module
public import RH.Coefficients.Score.Cross

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable {K : Type} [Field K] {p : ℕ} {D : LocalData R K p} {t : ℝ}

namespace Comparison
variable {J : Comparison G D t L}
    {X Y : Type} {T : J.Space X} {U : Bose R L Y} {e : X → Y}
    {w v : BoseWeight K L X} {a b : ℝ}

open LocalData

variable [CharZero K] {x y : Signal R L X}

def PairStep (J : Comparison G D t L) : Prop :=
  ∀ {X : Type} [Finite X] (T : J.Space X)
    {x y : Signal R L X} {a : ℕ} {A J₀ B : Pair},
    x.Vanishes → y.Vanishes →
    (∀ r ≤ 1, (T.atScale r).Taps x (Score.shift (r * (a*D.beta)) A)) →
    (∀ r ≤ 1, (T.atScale r).Taps x (Score.shift (r * (a*D.beta)) J₀)) →
    (∀ r ≤ 1, (T.atScale r).Taps y (Score.shift (r * D.owe a) B)) →
    J₀.site = B.site → J₀.b ≤ -B.b → -B.b < A.b →
    ∀ (w : BoseWeight K L X) {q : ℝ},
      J.Gap (J.cross T a A J₀ B) (D.separated w x y) q →
      J.Gap T (w * D.atom false (x*y)) (q + (1 + ‖B.site - A.site‖ / (A.b + B.b)))

private lemma paid_cells [Finite X] {a : ℕ} {A J₀ B : Pair} (pair : PairStep J)
    (hx : x.Vanishes) (hy : y.Vanishes)
    (hA : (∀ r ≤ 1, (T.atScale r).Taps x (Score.shift (r * (a*D.beta)) A)))
    (hJ : (∀ r ≤ 1, (T.atScale r).Taps x (Score.shift (r * (a*D.beta)) J₀)))
    (hB : (∀ r ≤ 1, (T.atScale r).Taps y (Score.shift (r * D.owe a) B))) {r : ℝ}
    (hj : J₀.site = B.site) (hz : J₀.b ≤ -B.b) (hgap : -B.b < A.b)
    (step : J.Paid (J.cross T a A J₀ B) (D.separated 1 x y) r) :
    J.Paid T (D.atom false (x * y)) (r+(1+‖B.site - A.site‖/(A.b+B.b))) := by
  refine step.prepend (J.cross_into T a A J₀ B) ?_
  intro w q prior
  rw [show BoseWeight.rename Sum.inl w * D.separated 1 x y = D.separated w x y by
    simp [separated,pairedWeight,mul_assoc]] at prior
  exact pair T hx hy hA hJ hB hj hz hgap w prior

variable [Fact p.Prime] {F G₀ : ℝ → ℝ}
namespace Rated

section Paired

variable {T : Bose R L X} (pair : PairStep J) {c : ℝ} {C : Pair} {a b : ℕ}
  (hx : J.Rated false T a x (.const c) F) (hy : J.Rated false T b y (.const c) G₀)
  (xt : T.Taps x 0) (yt : T.Taps y 0) (hx0 : x.Vanishes)
  (hC : T.Taps x C) (hc : 0 < c) (hcC : c ≤ C.b)

include pair hx hy xt yt hx0 hC hc hcC
local notation "u" => Signal.var (Sum.inr false)
local notation "v" => Signal.var (Sum.inr true)
local notation "ι" => Signal.rename Sum.inl

/-- At both scales, the tap needed for x is no higher than C. The tap
    needed for yη is covered by the old y tap and the assumed margin. -/
lemma product_order : J.Rated false T (a + b) (x * y) (.const c) (pairFee c C F G₀) := by
  intro Y _ U e he η δ hη
  rw [map_mul,mul_assoc]
  let m := min c δ
  have hm : 0 < m := lt_min hc hη.pos
  let q := a * D.beta + b * D.beta + m - c
  have hq : a * D.beta + b * D.beta < c + q := by unfold q; linarith only [hm]
  have hq' : q ≤ a * D.beta + b * D.beta := by
    unfold q
    linarith only [show m ≤ c from min_le_left ..]
  have ht' (r : ℝ) : (U.atScale r).Taps η ⟨0,q+r*D.owe (a+b)⟩ := by
    refine (hη.of_const r).lower ?_
    unfold q
    rw [Nat.cast_add, add_mul, LocalData.balance_false]
    linarith only [show m ≤ δ from min_le_right ..]
  let A : Pair := ⟨C.site, C.b - a * D.beta⟩
  let J₀ : Pair := ⟨0, -(a * D.beta)⟩
  let B : Pair := ⟨0, q - b * D.beta⟩
  have exact_fee : pairFee c C F G₀ δ =
      0 + F m + G₀ m + (1 + ‖B.site - A.site‖/(A.b+B.b)) := by
    have eq : A.b+B.b = C.b-c+m := by simp only [A,B,q]; ring
    rw [eq]
    simp only [pairFee,m,A,B,zero_sub,norm_neg,zero_add]
  have small {r : ℝ} (hr : r ≤ 1) (i : ℕ) : r * (i * D.beta) ≤ i * D.beta :=
    mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg i) D.beta_pos.le) hr
  rw [exact_fee]
  refine paid_cells (a:=a) (A := A) (J₀ := J₀) (B := B) pair (hx0.rename _) (hη.vanish.mul_left _) ?_ ?_ ?_ rfl
    (by simp only [J₀,B]; linarith only [hq']) (by simp only [A,B]; linarith only [hq,hcC]) ?_
  · intro r hr
    exact ((old_taps he r).taps hC).lower (by simp only [A]; linarith only [small hr a])
  · intro r hr
    exact ((old_taps he r).taps xt).lower (by change -(a*D.beta)+r*(a*D.beta) ≤ 0; linarith only [small hr a])
  · intro r hr
    have hh := Bose.Taps.mul (s := 0) (a := 0) ((old_taps he r).taps yt) (ht' r)
    refine hh.lower ?_
    simp only [B,LocalData.owe,Nat.cast_add]
    linarith only [small hr b]
  have ee := he.trans (J.cross_into U a A J₀ B)
  have hv := cross_v (J:=J) (U:=U) (a:=a) (A:=A) (J₀:=J₀) (B:=B) (c:=c)
    hm (by simp only [B,q]; linarith) rfl
  have hηu := cross_u (J:=J) (U:=U) (a:=a) (b:=b) (A:=A) (J₀:=J₀) (B:=B) (c:=c) (d:=q)
    hm (by simp only [J₀,q]; linarith) rfl hη.vanish hη.ok ht'
  unfold separated
  rw [map_mul, mul_assoc (ι (Signal.rename e y)),Signal.rename_rename,Signal.rename_rename]
  refine Paid.mul (Paid.mul ?_ (hx.extended ee hv)) (hy.extended ee hηu)
  rw [pairedWeight, map_one, one_mul]
  exact cross_paid

end Paired
end Rated
end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
