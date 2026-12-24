module
public import RH.Prices.WireGrid.Direct.DirectPacking
public import RH.Prices.WireGrid.Direct.DirectFunding
public import RH.Prices.Market.Narrow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The power and the spectator are kept together in the issued grade.
Only a nonnegative final grade needs to fit inside the prescribed menu. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Finset
open TensorHeight.Spool TensorHeight.Request Multiplicative
open scoped Classical Pointwise
namespace FiniteStock.Direct

variable {K P S T : Type} [Field K] [Fintype P]
  {d : Tariff K S} {χ : P → T → S} {x y : Obj K T}
  {a b c g : ℝ} {r : ℚ} {s : Obj K S} {J l : ℕ}

section
variable [NumberField K] [TensorHeight.Rows K]
def offset (m : ℤ) : Program (1 : Obj K T) (1-(m:ℝ)) := by
  let r := Raw.one K T
  refine ⟨r.X,r.lay,r.val,.refl _,_,.graded (fun _ => isIntegral_one)
    (fun _ => 1-(m:ℝ)) (tax_const _).le (fun _ => .atom r.val m) (fun _ => rfl) ?_⟩
  intro t
  have e : 0 ≤ 1-(m:ℝ)+m := by linarith
  exact (LocalBound.unit t).mono e

lemma offset_bill (d : Tariff K S) (χ : P → T → S) (r : ℚ) (m : ℤ) :
    Bill d χ r (offset m) (r*m) := by
  intro n _ t i nz
  let R : Program (1 : Obj K T) (1-(m:ℝ)) := offset m
  let X := (R.tree.rows n).obj (R.L.pow n) t i
  have rel : (1:Obj K T).Res X := by
    apply Obj.Res.pure one_ne_zero
    let z := (R.tree.rows n).row t i
    have e : z = fun _ => z (fun _ => ()) := funext fun k =>
      congrArg z (funext fun _ => Subsingleton.elim (α:=Unit) _ _)
    change (R.L.pow n).Pure z
    rw [e]
    exact Layout.pure_const _ _
  have grade : (R.tree.rows n).grade t i = (n:ℤ)*m := by
    apply GradedSum.degree (Raw.one K T).val
    intro e
    apply nz
    exact (Raw.obj_zero (r:=Raw.of (R.L.pow n) ((R.tree.rows n).row t i))).mpr e
  change ColumnCosts d χ X ((n:ℝ)*(r*m)-r*((R.tree.rows n).grade t i : ℝ))
  rw [grade,Int.cast_mul,Int.cast_natCast]
  exact ((ColumnCosts.one d χ).change rel).mono (le_of_eq (by ring))

lemma Funded.finish (h : Funded d χ r x c) (hr : 0 ≤ r) (room : c+r*(2+g) ≤ b) :
    ∃ R : Program x (-g), Bill d χ r R b := by
  obtain ⟨a,R,fee⟩ := h
  let m := ⌈a+1+g⌉
  have low : a+(1-(m:ℝ)) ≤ -g := by linarith only [Int.le_ceil (a+1+g)]
  suffices ∃ Y : Program (x*1) (-g), Bill d χ r Y b by rw [mul_one] at this; exact this
  let Y := R.mul (offset m)
  have bound : c-r*a+r*m ≤ b := by
    have u : (m:ℝ) ≤ a+1+g+1 := (Int.ceil_lt_add_one _).le
    linarith only [room,mul_le_mul_of_nonneg_left u (Rat.cast_nonneg.mpr hr : (0:ℝ) ≤ r)]
  have ok : Bill d χ r Y b := (fee.join (offset_bill d χ r m)).more bound
  exact ⟨Y.mono low,fun n hn t i => ok n hn t i⟩

lemma repetitions {U : Set (Obj K T)}
    (paid : ∀ x ∈ U, ∃ R : Program x a, Bill d χ r R b)
    (hl : 0 < l) (h : x ∈ U^l) : ∃ Y : Program x (l*a), Bill d χ r Y (l*b) := by
  induction l generalizing x with
  | zero => omega
  | succ l ih =>
    by_cases e : l = 0
    · subst l
      rw [zero_add,pow_one] at h
      rw [zero_add,Nat.cast_one,one_mul,one_mul]
      exact paid x h
    rw [pow_succ] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    obtain ⟨A,ha⟩ := ih (Nat.pos_of_ne_zero e) hy
    obtain ⟨B,hb⟩ := paid z hz
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    exact ⟨A.mul B,ha.join hb⟩

end

def issued (d : Tariff K S) (χ : P → T → S) (r : ℚ) (s : Obj K S) (a : ℝ)
    (n : ℕ) (j : ℤ) (x : Obj K T) : Prop :=
  ∃ c : P → ℝ, (∑ p, c p) ≤ n*a-r*j ∧
    ∀ p, CertifiedOrder {Obj.map (χ p) x} ({s^n} * stock d (c p))

lemma issued.mul {j k : ℤ} (u : issued d χ r s a J j x) (v : issued d χ r s a l k y) :
    issued d χ r s a (J+l) (j+k) (x*y) := by
  obtain ⟨c,ec,hc⟩ := u
  obtain ⟨f,ef,hf⟩ := v
  refine ⟨fun p => c p+f p,?_,fun p => ?_⟩
  · rw [sum_add_distrib,Nat.cast_add,Int.cast_add]
    exact (add_le_add ec ef).trans_eq (by ring)
  · rw [map_mul,pow_add]
    apply (combine (hc p) (hf p)).trans
    rw [mul_mul_mul_comm,Set.singleton_mul_singleton]
    exact CertifiedOrder.of_sub (Set.mul_subset_mul Set.Subset.rfl (stock_mul ..))

def bank (d : Tariff K S) (χ : P → T → S) (r : ℚ) (s : Obj K S) (a : ℝ) :
    Submonoid (GradedTensor K T) where
  carrier := {z | issued d χ r s a (toAdd z.1.1) (toAdd z.2) z.1.2}
  one_mem' := by
    change issued d χ r s a 0 0 1
    refine ⟨fun _ => 0,by simp,fun p => ?_⟩
    rw [map_one,pow_zero,Set.singleton_one,one_mul]
    exact Affordable.one _
  mul_mem' := by
    rintro ⟨⟨n,x⟩,j⟩ ⟨⟨m,y⟩,k⟩ h e
    exact issued.mul h e

/-- Choose one column for the entire output term. All placements send
its visible positions back to their original sites. -/
lemma select_column [Nonempty P] {i : S → T} {z : Obj K S}
    (keep : ∀ p, Function.LeftInverse (χ p) i) (hr : 0 ≤ r)
    {j : ℤ} (hj : 0 ≤ j)
    (fee : issued d χ r s (Fintype.card P * a) J j (Obj.map i z)) :
    CertifiedOrder {z} ({s^J} * stock d (J*a)) := by
  obtain ⟨c,h,pay⟩ := fee
  have total : (∑ p, c p) ≤ ∑ _p : P, (J:ℝ)*a := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact h.trans ((sub_le_self _ (mul_nonneg (Rat.cast_nonneg.mpr hr)
      (show (0:ℝ) ≤ j by exact_mod_cast hj))).trans_eq (by ring))
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty total
  have here := pay p
  rw [Obj.leftInverse_map (keep p)] at here
  apply here.trans
  apply CertifiedOrder.of_sub
  apply Set.mul_subset_mul Set.Subset.rfl
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨n,hn.trans hp,rfl⟩

theorem redeem [Finite S] [Nonempty S] [Nonempty P] {V : Set (Obj K S)} {i : S → T}
    {m : ℕ} {z : Obj K S} (pack : Packs d V a)
    (keep : ∀ p, Function.LeftInverse (χ p) i) (hr : 0 ≤ r)
    (safe : ∃ j : ℤ, 0 ≤ j ∧ issue J (Obj.map i z) j ∈
      bank d χ r s (Fintype.card P * (m:ℝ) * a)) :
    CertifiedSpan z (({s} * V^m)^J) := by
  obtain ⟨j,hj,fee⟩ := safe
  change issued d χ r s _ J j (Obj.map i z) at fee
  rw [mul_assoc] at fee
  have supply := select_column keep hr hj fee
  apply CertifiedOrder.buy _ (Set.mem_singleton _)
  apply supply.trans
  rw [mul_pow,Set.singleton_pow,←pow_mul,mul_comm m J]
  have group := purchase pack (J*m)
  rw [Nat.cast_mul,mul_assoc] at group
  exact both (CertifiedOrder.of_sub Set.Subset.rfl) group

end FiniteStock.Direct
end
