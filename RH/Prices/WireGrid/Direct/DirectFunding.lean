module
public import RH.Prices.WireGrid.Direct.DirectBase
public import RH.Prices.Height.Reserve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Record a separate cost for each placement and add across columns. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Finset
open TensorHeight.Spool
open scoped Classical Pointwise
namespace FiniteStock.Direct

variable {K P S T U : Type} [Field K] [Fintype P]
  {d : Tariff K S} {χ : P → T → S} {x y : Obj K T}

/-- Keep one bound per column while the total charge is additive.
One column will be chosen after all factors of the term are combined. -/
def ColumnCosts (d : Tariff K S) (χ : P → T → S) (x : Obj K T) (a : ℝ) : Prop :=
  ∃ c : P → ℝ, (∑ p, c p) ≤ a ∧ ∀ p, Affordable d (Obj.map (χ p) x) (c p)

variable {a b : ℝ}

lemma ColumnCosts.mono (h : ColumnCosts d χ x a) (le : a ≤ b) : ColumnCosts d χ x b := by
  obtain ⟨c,e,l⟩ := h
  exact ⟨c,e.trans le,l⟩

lemma ColumnCosts.change (h : ColumnCosts d χ x a) (r : x.Res y) : ColumnCosts d χ y a := by
  obtain ⟨c,e,l⟩ := h
  exact ⟨c,e,fun p => (l p).change (r.map (χ p))⟩

lemma ColumnCosts.mul (h : ColumnCosts d χ x a) (l : ColumnCosts d χ y b) :
    ColumnCosts d χ (x*y) (a+b) := by
  obtain ⟨c,ec,hc⟩ := h
  obtain ⟨f,ef,hf⟩ := l
  refine ⟨fun p => c p+f p,?_,fun p => ?_⟩
  · rw [sum_add_distrib]; exact add_le_add ec ef
  · rw [map_mul]; exact (hc p).mul (hf p)

lemma ColumnCosts.one (d : Tariff K S) (χ : P → T → S) : ColumnCosts d χ 1 0 := by
  refine ⟨fun _ => 0, by simp, fun p => ?_⟩
  rw [map_one]
  exact Affordable.one _

lemma ColumnCosts.pow (h : ColumnCosts d χ x a) (n : ℕ) : ColumnCosts d χ (x^n) (n*a) := by
  obtain ⟨c,e,l⟩ := h
  refine ⟨fun p => (n:ℝ)*c p,?_,fun p => ?_⟩
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)
  · rw [map_pow]; exact (l p).pow n


variable [NumberField K] [TensorHeight.Rows K] {c g : ℝ} {r : ℚ}

def Bill (d : Tariff K S) (χ : P → T → S) (r : ℚ) (R : Program x a) (c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ t (i : (R.tree.rows n).I),
    (R.tree.rows n).obj (R.L.pow n) t i ≠ 0 →
    ColumnCosts d χ ((R.tree.rows n).obj (R.L.pow n) t i) (n*c-r*((R.tree.rows n).grade t i:ℝ))

def Funded (d : Tariff K S) (χ : P → T → S) (r : ℚ) (x : Obj K T) (c : ℝ) : Prop :=
  ∃ a : ℝ, ∃ R : Program x a, Bill d χ r R (c-r*a)

lemma Bill.more {R : Program x a} (h : Bill d χ r R b) (le : b ≤ c) :
    Bill d χ r R c := by
  intro n hn t i nz
  exact (h n hn t i nz).mono (sub_le_sub (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)) le_rfl)

lemma Bill.join {R : Program x a} {Y : Program y b}
    (h : Bill d χ r R c) (l : Bill d χ r Y g) :
    Bill d χ r (R.mul Y) (c+g) := by
  rintro n hn t ⟨i,j⟩
  let u := R.tree.rows n
  let v := Y.tree.rows n
  erw [merge_obj R.L Y.L u v t i j]
  intro nz
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp nz
  apply ((h n hn t i hu).mul (l n hn t j hv)).mono
  change _ ≤ n*(c+g) - r*((u.grade t i + v.grade t j : ℤ) : ℝ)
  simp only [u,v,Int.cast_add]
  exact le_of_eq (by ring)

lemma Bill.copies {R : Program x a} (h : Bill d χ r R c) {m : ℕ} (hm : 0 < m) :
    Bill d χ r (R.pow hm) (m*c) := by
  intro n hn t i
  erw [repeat_obj R.L m n (R.tree.rows (m*n)) t i]
  intro nz
  have h' := h (m*n) (Nat.mul_pos hm hn) t i nz
  rwa [Nat.cast_mul,mul_comm (m:ℝ),mul_assoc] at h'

lemma Funded.more (h : Funded d χ r x b) (le : b ≤ c) : Funded d χ r x c := by
  obtain ⟨a,R,hR⟩ := h
  exact ⟨a,R,hR.more (sub_le_sub le le_rfl)⟩

lemma Funded.mul (h : Funded d χ r x c) (l : Funded d χ r y g) :
    Funded d χ r (x*y) (c+g) := by
  obtain ⟨a,R,hR⟩ := h
  obtain ⟨b,Y,hY⟩ := l
  exact ⟨_,R.mul Y,(hR.join hY).more (le_of_eq (by ring))⟩

lemma Funded.pow (h : Funded d χ r x c) {m : ℕ} (hm : 0 < m) :
    Funded d χ r (x^m) (m*c) := by
  obtain ⟨a,R,hR⟩ := h
  exact ⟨_,R.pow hm,(hR.copies hm).more (le_of_eq (by ring))⟩

lemma Funded.one : Funded d χ r (1 : Obj K T) 0 := by
  let z := Raw.one K T
  let u : Program (1 : Obj K T) 0 := ⟨z.X,z.lay,z.val,.refl _,0,
    TensorHeight.Basis.plain (L:=z.lay) (v:=z.val) (a:=0)
      (fun _ => isIntegral_one) (fun _ => 0) (tax_const _).le
      (fun t => LocalBound.unit t)⟩
  refine ⟨0,u,?_⟩
  intro n _ t i _
  change ColumnCosts d χ (z.power n).obj (n*(0-r*0)-r*((0:ℤ):ℝ))
  simp only [Raw.power_obj,show z.obj = 1 from rfl,one_pow,Int.cast_zero,mul_zero,sub_zero]
  exact ColumnCosts.one d χ

def Plain (R : Program x a) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ t (i : (R.tree.rows n).I),
    ((R.tree.rows n).grade t i = 0) ∧ (x^n).Res ((R.tree.rows n).obj (R.L.pow n) t i)

lemma plain (f : U → T) (r : Raw K U) (z : K) (hz : z ≠ 0) (a : ℝ)
    (integral : IntegralEntries (z • r.val))
    (arch : let := Fintype.ofFinite r.X
            LocalBound (.inr ()) (z • r.val) a) :
    ∃ R : Program (Obj.map f r.obj) (a / total K), Plain R := by
  let := Fintype.ofFinite r.X
  let L := r.lay.map f
  let Y := (Raw.of L (z • r.val)).obj
  have inv : Y.Res (Obj.map f r.obj) := by
    apply Obj.res_obj.mpr
    change L.Res (z • r.val) L r.val
    have eq : (fun i => (z • r.val) i * z⁻¹) = r.val := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hz, one_mul]
    simpa only [eq] using Layout.res_mul (z • r.val) (L.pure_const z⁻¹)
  have rel : (Obj.map f r.obj).Res Y := by
    apply Obj.res_obj.mpr
    rw [show z • r.val = (fun j => r.val j * z) from funext fun _ => mul_comm ..]
    exact Layout.res_mul _ (L.pure_const _)
  let charges : LocalIndex K → ℝ := Sum.elim (fun _ => 0) (fun _ => a)
  have bound (t) : LocalBound t (z • r.val) (charges t) := by
    cases t with
    | inl => exact fun x => RowBound.of_int _ (integral x)
    | inr => exact arch
  refine ⟨⟨r.X,L,z • r.val,inv,0,.plain integral charges (by simp [tax,mass,charges]) bound⟩,?_⟩
  intro n _ t i
  refine ⟨rfl,?_⟩
  change (Obj.map f r.obj ^ n).Res ((Raw.of L (z • r.val)).power n).obj
  rw [Raw.power_obj]
  exact rel.pow n

lemma reserve (i : S → T) (x : Obj K S) :
    ∃ r : Program (Obj.map i x) ((Reserve.cost x:ℝ)/total K), Plain r := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  have hz : Reserve.denom r ≠ 0 :=
    (FiniteHeight.clears (Reserve.rational K) (Set.finite_range r.val).toFinset).1
  exact plain i r _ hz _ (Reserve.multiple r) (Reserve.arch r)

lemma of_plain {R : Program x a} (h : Plain R) (read : ColumnCosts d χ x c)
    (room : c+(r:ℝ)*a ≤ b) : Funded d χ r x b := by
  refine ⟨_,R,?_⟩
  intro n hn t i _
  obtain ⟨z,cost⟩ := h n hn t i
  rw [z,Int.cast_zero,mul_zero,sub_zero]
  exact ((read.pow n).change cost).mono (mul_le_mul_of_nonneg_left
    (le_sub_iff_add_le.mpr room) (Nat.cast_nonneg _))

lemma of_reserve (d : Tariff K S) (χ : P → T → S) (Y : Obj K U) (f : U → T)
    (read : ColumnCosts d χ (Obj.map f Y) c)
    (room : c+(r:ℝ)*(Reserve.cost Y / total K) ≤ b) :
    Funded d χ r (Obj.map f Y) b := by
  obtain ⟨R,h⟩ := reserve f Y
  exact of_plain h read room

lemma of_bit (d : Tariff K S) (χ : P → T → S) (i j : T) (fit : g+r ≤ c)
    (read : ColumnCosts d χ (Raw.edge K i j (Fin 2)).obj g) :
    Funded d χ r (Raw.edge K i j (Fin 2)).obj c := by
  let x := Raw.edge K i j (Fin 2)
  have int : IntegralEntries x.val := by
    intro z
    change IsIntegral ℤ (Tensor.wire (Fin 2) K z)
    unfold Tensor.wire
    split
    · exact isIntegral_one
    exact isIntegral_zero
  have bound : 1/total K ≤ (1:ℝ) := by
    have one : 1 ≤ total K := by rw [Reserve.total_eq,Reserve.count]; simp
    simpa using one_div_le_one_div_of_le zero_lt_one one
  let standard : Fintype (Fin 2 × Fin 2) := inferInstance
  have h := plain id x (1:K) one_ne_zero 1 (by rwa [one_smul]) (by
    rw [one_smul]
    let w := Tensor.wire (Fin 2) K
    let ft := Fintype.ofFinite x.X
    have eq : ft = standard := Subsingleton.elim _ _
    change @Finset.sum (Fin 2 × Fin 2) ℝ _ (@Finset.univ _ ft)
      (fun z => ‖Rows.arch K (w z)‖) ≤ (2:ℝ)^(1:ℝ)
    rw [eq,Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two,w,Tensor.wire])
  rw [Obj.map_id] at h
  obtain ⟨R,hR⟩ := h
  have hR' : Plain (R.mono bound) := by
    intro n hn t i
    exact hR n hn t i
  exact of_plain hR' read (by simpa only [mul_one] using fit)

end FiniteStock.Direct
end
