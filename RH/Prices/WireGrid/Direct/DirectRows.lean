module
public import RH.Prices.WireGrid.Direct.DirectBase
public import RH.Prices.WireGrid.Data.WireSale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Cost of one coefficient of a power. Compute it by multiplying
the first letter by the complementary coefficient. The bit at a
binary sum was attached to both children when they were quoted. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open scoped Classical Pointwise
namespace FiniteStock.Direct
variable {K S : Type} [Field K] {d : Tariff K S} {x y : Obj K S} {a b : ℝ}
  {I X : Type} [Fintype I] [Fintype X] {L : Layout S X}

def TermFee (d : Tariff K S) (x : Obj K S) (a : ℝ) : Prop :=
  x ≠ 0 → Affordable d x a

lemma TermFee.mul (h : TermFee d x a) (k : TermFee d y b) : TermFee d (x*y) (a+b) :=
  fun nz => (h (left_ne_zero_of_mul nz)).mul (k (right_ne_zero_of_mul nz))

lemma TermFee.change (h : TermFee d x a) (r : x.Res y) : TermFee d y a :=
  fun nz => (h (r.ne nz)).change r

lemma TermFee.join {g : I → S} (hg : L.supp ⊆ Set.range g) (v : Bool → X → K)
    (k : ℕ) (h : ∀ i, TermFee d
      ((Raw.of L (v i)).obj * (Raw.label K g Bool).obj^(k+1)) b) :
    TermFee d ((Raw.of L (∑ i, v i)).obj * (Raw.label K g Bool).obj^k) b := by
  intro live
  obtain ⟨i,hi⟩ : ∃ i, (Raw.of L (v i)).obj ≠ 0 := by
    by_contra! he
    apply left_ne_zero_of_mul live
    apply Raw.obj_zero.mpr
    change ∑ j, v j = 0
    exact Finset.sum_eq_zero (fun j _ => Raw.obj_zero.mp (he j))
  let bit := (Raw.label K g Bool).obj
  have on : bit ≠ 0 := Raw.label_ne _ _ _
  let Y j := (Raw.of L (v j)).obj * bit
  have active : Live (Set.range Y) :=
    ⟨Y i,Set.mem_range_self i,mul_ne_zero hi on⟩
  have supply := (tx_sum L v g hg _ active (fun j => Set.mem_range_self j)).mul_right {bit^k}
  rw [Set.singleton_mul_singleton] at supply
  apply Affordable.through supply
  rintro _ ⟨_,⟨j,rfl⟩,_,rfl,rfl⟩
  change Affordable d (Y j * bit^k) b
  rw [show Y j * bit^k = (Raw.of L (v j)).obj * bit^(k+1) by rw [pow_succ',←mul_assoc]]
  by_cases hz : (Raw.of L (v j)).obj = 0
  · rw [hz,zero_mul]
    exact (h i (mul_ne_zero hi (pow_ne_zero _ on))).change (Obj.Res.zero _)
  exact h j (mul_ne_zero hz (pow_ne_zero _ on))

lemma cons_label (g : I → S) (k n : ℕ) (v : X → K) (w : (Fin n → X) → K)
    (hv : TermFee d ((Raw.of L v).obj * (Raw.label K g Bool).obj^k) a)
    (hw : TermFee d (Raw.of (L.pow n) w).obj b) :
    TermFee d ((Raw.of (L.pow (n+1)) (fun x => v (x 0) * w (fun i => x i.succ))).obj *
      (Raw.label K g Bool).obj^k) (a+b) := by
  let read (x : Fin (n+1) → X) := (x 0,fun i : Fin n => x i.succ)
  have loc : (L.pow (n+1)).Local (L.prod (L.pow n)) read :=
    fun _ _ _ e => ⟨e _,fun _ => e _⟩
  have res : ((Raw.of L v).obj * (Raw.of (L.pow n) w).obj).Res
      (Raw.of (L.pow (n+1)) (tmul v w ∘ read)).obj :=
    Obj.res_obj.mpr (Layout.res_pull (tmul v w) loc)
  have pay := hv.mul hw
  rw [mul_right_comm] at pay
  exact pay.change (res.mul (.refl _))

/-- A term of grade e can use n times the base charge, less r e.
This works also for negative exponents and for repeated leaves. -/
theorem coefficient (g : I → S) {r u : ℚ} {A : Layout I X}
    (w : GradedSum K X)
    (bill : ∀ y ∈ WireTicket.quotes A r u w 0,
      Affordable d (Obj.map g y.1) ((y.2:ℝ)+1))
    (n : ℕ) (j : ℤ) :
    TermFee d (Raw.of ((A.map g).pow n) (w.term n j)).obj
      ((n:ℝ)*u-(r:ℝ)*j) := by
  induction n generalizing j with
  | zero =>
    by_cases h : j = 0
    · subst j
      simp only [Nat.cast_zero,Int.cast_zero,mul_zero,zero_mul,sub_zero]
      exact fun _ => (Affordable.one d).change (Obj.Res.pure one_ne_zero
        (by simpa [GradedSum.term] using ((A.map g).pow 0).pure_const (1:K)))
    · intro hz
      exact (hz (Raw.obj_zero.mpr (funext fun i => ite_eq_right h))).elim
  | succ n ih =>
    let L := A.map g
    have sub : (L.pow (n+1)).supp ⊆ Set.range g := by
      apply (L.supp_pow _).trans
      rw [show L = A.map g from rfl,Layout.supp_map]
      exact Set.image_subset_range _ _
    let output (t : GradedSum K X) (x : Fin (n+1) → X) := GradedSum.step (w.term n) j x t
    let cost := (↑(n+1:ℕ):ℝ)*u-(r:ℝ)*j
    have step (t : GradedSum K X) (k : ℕ) (le : WireTicket.quotes A r u t k ⊆
        WireTicket.quotes A r u w 0) :
        TermFee d ((Raw.of (L.pow (n+1)) (output t)).obj * (Raw.label K g Bool).obj^k) cost := by
      induction t generalizing k with
      | atom z e =>
        have first : TermFee d ((Raw.of L z).obj * (Raw.label K g Bool).obj^k)
            ((u:ℝ)-r*e) := by
          intro alive
          have nz : z ≠ 0 := fun h => left_ne_zero_of_mul alive (Raw.obj_zero.mpr h)
          have p := bill _ (le (by rw [WireTicket.quotes,ite_eq_right nz];exact Finset.mem_singleton_self _))
          change Affordable d (Obj.map g (WireTicket.entry A z k)) (((u-1-r*e:ℚ):ℝ)+1) at p
          rw [WireTicket.entry,map_mul,map_pow,←Raw.map_obj,←Raw.map_obj,Raw.map_label] at p
          refine p.mono ?_
          push_cast; linarith
        have use := cons_label g k n z (w.term n (j-e)) first (ih (j-e))
        rw [show (u:ℝ)-r*e+(n*u-(r:ℝ)*((j-e:ℤ):ℝ)) = cost by unfold cost;push_cast;ring] at use
        exact use
      | join l t hl ht =>
        rw [WireTicket.quotes,Finset.union_subset_iff] at le
        let a (i : Bool) := if i then output t else output l
        have eq : output (.join l t) = ∑ i,a i := by
          rw [Fintype.sum_bool,add_comm (a true) (a false)];ext x;simp [a,output,GradedSum.step]
        rw [eq]
        apply TermFee.join sub a
        rintro (_|_)
        · exact hl _ le.1
        · exact ht _ le.2
    rw [show w.term (n+1) j = output w from funext fun x => by simp only [GradedSum.term,output]]
    simpa only [pow_zero,mul_one] using step w 0 (Finset.Subset.refl _)

end FiniteStock.Direct
end
