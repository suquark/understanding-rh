import Supplement.Sector.TicketProfile

/-! Charge the wires that remain after bit recovery. Each printed
crossing point corresponds to one actual diagonal on the binary table. -/
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open UniformDigits UniformDigits.Whole.End UniformDigits.BinaryCompute UniformDigits.BinomialRead
open ExactPrice

open RampBand
namespace TicketAmounts

section
variable {I : Type} [Fintype I] [Encodable I]

/-- The encoding orders the sum without choosing representatives of a multiset. -/
def listing (I : Type) [Fintype I] [Encodable I] : List I :=
  letI : LinearOrder I := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  Finset.univ.sort (· ≤ ·)

lemma listing_all (i : I) : i ∈ listing I := by
  unfold listing
  exact (Finset.mem_sort _).mpr (Finset.mem_univ _)

lemma listing_nodup : (listing I).Nodup := by
  unfold listing
  exact Finset.sort_nodup _ _

def amountList (f : I → Amount) : List I → Amount
  | [] => Amount.zero
  | i::is => (f i).add (amountList f is)

omit [Fintype I] [Encodable I] in
private lemma amountList_val (f : I → Amount) (l : List I) :
    (amountList f l).val = (l.map fun i => (f i).val).sum := by
  induction l with
  | nil => simp [amountList]
  | cons i l ih => simp [amountList,ih]

lemma sum_price (f : I → Amount) :
    (amountList f (listing I)).val = ∑ i, (f i).val := by
  classical
  rw [amountList_val, ← List.sum_toFinset _ listing_nodup]
  have he : (listing I).toFinset = Finset.univ := by
    ext i
    simp [listing_all]
  rw [he]
end

def Shape.bill (s : Shape) (D : ℕ) (b : ℚ) (hb : 1 < b) : Amount :=
  let e := exponent D s.ξ
  if he : 0 < e then
    Amount.scale s.span (ExactAmounts.amount _ (ExactAmounts.ref_pos hb he))
  else Amount.zero

lemma Match.bill {s : Shape} {r h : Pair} (m : Match s r h)
    {M : Mask} (eq : M.dummyProfile = (h-r).pl⁺)
    {D : ℕ} (hd : 0 < D) (hx : s.ξ.den ∣ D) {b : ℚ} (hb : 1 < b) :
    (s.bill D b hb).val = M.dummy (ExactAmounts.temp D b) := by
  have e := clears m.pos hx
  have pos : 0 < (s.ξ:ℝ) := by exact_mod_cast m.pos
  have span : 0 < (s.span:ℝ) := by exact_mod_cast m.positive
  have he : 0 < exponent D s.ξ :=
    Nat.cast_pos.mp (e ▸ mul_pos (Nat.cast_pos.mpr hd) pos : (0:ℝ) < exponent D s.ξ)
  rw [Shape.bill, dite_eq_left he]
  refine (ExactAmounts.exact_reference hd hb he e eq span pos ?_ ?_).symm
  · rw [show (h - r).site = h.site - r.site from rfl,
        m.tap, m.row, Shape.span, Rat.cast_sub, sub_smul]
  rw [Pair.sub_b,m.front,m.back,Shape.ξ,Rat.cast_div,Rat.cast_add,
    mul_div_cancel₀ _ span.ne']
  ring


def Shape.retained (s : Shape) : Shape := {s with front := min (2*s.front) s.back}

variable (v : Params) (n : ℕ) (T : Restart.Table)

def Cleared (H w : ℕ) : Prop :=
  ∀ d, (shape v n T H w d).retained.ξ.den ∣ denominator H

def priceTotal : Amount :=
  Amount.scale (∑ i : BinaryAngles.Idx v n,
    ((atPosition v i.1).e:ℚ)*(32*v.m+(v.m:ℚ)^10)) (Amount.ofNat 2)

def referenceTotal (s : LayerScale) (w : ℕ) : Amount :=
  amountList (fun d => (shape v n T s.H w d).retained.bill
    (denominator s.H) _ (u_gt v n T s w)) (listing _)

def basePrice (s : LayerScale) (w : ℕ) : Amount :=
  (priceTotal v n).add (referenceTotal v n T s w)

variable {outer core : Band} (reg : RegularL v.b v.m v.q outer core)
    (ht : Restart.Prints T outer) (s : LayerScale) (w : ℕ)

lemma price_ok :
    (priceTotal v n).val = ∑ i, (Single.plan v n reg i).price := by
  rw [priceTotal,Amount.val_scale,Amount.val_nat]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Intervals.price,mul_assoc,mul_comm _ (Real.log _)]
  rfl


private lemma marked (d : Axis v n T w) :
    let a := Single.plan v n reg
    let i := rowEquiv v n T reg ht w d
    let r := Rows.row a n w s.H i
    let p := Rows.dest a n w s.H i
    let b := Rows.nextCost a n w s.H i
    Match (shape v n T s.H w d).retained r ⟨p,-b⟩ := by
  intro a i r p b
  let f := shape v n T s.H w d
  have m := matches_shape v n T reg ht s.H w d
  have hf : (f.retained.front:ℝ) = b := by
    have key : b = min (2 * - (Rows.loc a n w s.H i).b) r.b := by
      dsimp only [b,r]
      generalize i = k
      rcases k with ⟨⟨j,k⟩|u,z⟩
      · change min ((a j).backCost z) (2 * (a j).power k z) =
          min (2 * - -(a j).power k z) ((a j).backCost z)
        rw [neg_neg,min_comm]
      change seed s.H/64 = min (2 * - -(seed s.H/64)) (seed s.H/64)
      rw [neg_neg,min_eq_right (by linarith only [seed_pos s.H])]
    change b = min (2 * - (Rows.loc (Single.plan v n reg) n w s.H
      (rowEquiv v n T reg ht w d)).b) (Rows.row (Single.plan v n reg) n w s.H
      (rowEquiv v n T reg ht w d)).b at key
    rw [key,m.front,m.back,neg_neg]
    simp [f,Shape.retained]
  refine ⟨m.tap,m.row,congrArg Neg.neg hf.symm,m.back,m.positive,?_⟩
  have hx := Rows.separated' a n w s.H i
  have hb : -b < (f.back:ℝ) := hx.trans_eq m.back
  have hf' : 0 < (f.retained.front:ℝ) + f.back := by rw [hf]; linarith only [hb]
  exact_mod_cast hf'

include ht in
theorem reference_ok (hc : Cleared v n T s.H w) : (referenceTotal v n T s w).val =
    ∑ d, (Rows.reserve (Single.plan v n reg) n w s.H d).dummy (k v n T s w) := by
  rw [referenceTotal,sum_price]
  refine Fintype.sum_equiv (rowEquiv v n T reg ht w) _ _ fun d => ?_
  refine (marked v n T reg ht s w d).bill ?_ (den_pos s.H) (hc d) (u_gt v n T s w)
  exact ExactAmounts.two_facets _ _ _ () (fun _ => rfl) (fun _ => rfl)
    (fun _ => (inferInstance : IsEmpty Empty))

include ht in
theorem base_ok (hc : Cleared v n T s.H w) : (basePrice v n T s w).val =
    (∑ i, (Single.plan v n reg i).price) -
      (∑ i, (Single.plan v n reg i).gap (k v n T s w)) +
      ∑ d, (Rows.mask (Single.plan v n reg) n w s.H d).dummy (k v n T s w) := by
  rw [basePrice,Amount.val_add,price_ok v n reg,reference_ok v n T reg ht s w hc,
    ← Rows.total_diff _ n w s.H (positive v n T s w)]
  ring

end TicketAmounts
