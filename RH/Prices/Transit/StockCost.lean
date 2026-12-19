module
public import RH.Prices.Transit.StockPrice
public import RH.Prices.Transit.BoardRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open TensorHeight TensorHeight.Panel
variable {K S T : Type} [Field K]

open TensorHeight.Checked (comparisons capRow)
variable {w : Cube.Checked.Outline K}


lemma star_bound (R : Rows K w.B) (star : Stock.Star w) (m : ℕ) (hm : 0 < m) :
    let I := (comparisons w).map (capRow m)
    let N := pad (I.take w.window.pairs.length)
    ∀ᶠ p in R.rows, ∀ {a δ : ℝ}, 0 ≤ a → a ≤ δ →
      (∀ u ∈ I, m * charge p u - (u.2.2 : ℝ) * a ≤ δ) →
      label p id ≤ (Fintype.card w.B:ℝ) * ((N/m:ℕ) + 1 : ℝ) * δ := by
  intro I N
  obtain ⟨z,hz⟩ := star
  have full : N + 1 ≤ m * (N/m+1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div N m
    have := Nat.mod_lt N hm
    omega
  filter_upwards [FiniteStock.star R id z,R.laws.zero,pay_one R] with p width zero unit a δ na off cost
  have bound (i : w.B) : distTable p z i ≤ ((N/m:ℕ) + 1 : ℝ) * δ := by
    let u := capRow m (note (Raw.edge K i z (Fin 2)).obj, 1, dist (w.b i) (w.b z))
    have mem : u ∈ I.take w.window.pairs.length := by
      let f := fun j : w.B × w.B =>
        capRow m (note (Raw.edge K j.1 j.2 (Fin 2)).obj,1,dist (w.b j.1) (w.b j.2))
      have head : I.take w.window.pairs.length = w.window.pairs.map f := by
        simp only [I,comparisons,Panel.rows,List.map_append,List.map_map,List.append_assoc]
        rw [List.take_left' (by simp)]
        rfl
      rw [head]
      exact List.mem_map.mpr ⟨(i,z),hz i,rfl⟩
    have row := cost u (List.mem_of_mem_take mem)
    have edge : charge p u = distTable p z i := by
      rw [charge, show u.1 = note (Raw.edge K i z (Fin 2)).obj from rfl,
        pay_note (p:=p) zero unit,show u.2.1 = 1 from rfl,unit,sub_zero]
      exact congrArg p (Raw.edge_symm _ _ _)
    rw [edge] at row
    have cap : (u.2.2:ℝ) ≤ N := by exact_mod_cast (cover _ u mem)
    have step := (mul_le_mul_of_nonneg_right cap na).trans
      (mul_le_mul_of_nonneg_left off (Nat.cast_nonneg N))
    have count : (N:ℝ) + 1 ≤ m * ((N/m:ℕ)+1:ℝ) := by exact_mod_cast full
    have many := mul_le_mul_of_nonneg_right count (na.trans off)
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))).mp
    linarith only [row,step,many]
  refine width.trans ((Finset.sum_le_sum (fun i _ => bound i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]


lemma pass_of_rows {p : Price K w.B} {a : ℝ} (_pos : 0 < a)
    (zero : p 0 = 0) (unit : pay p 1 = 0)
    (v : ∀ u ∈ comparisons w, charge p u / a < u.2.2 + w.window.tol) :
    Pass w (fun x => p x/a) := by
  simp only [comparisons,Panel.rows,List.forall_mem_append,List.forall_mem_map,charge,
    pay_note zero unit,unit,sub_zero,zero_sub,neg_div] at v
  refine ⟨?_,fun W hW => (v.2 _ hW).le⟩
  intro i hi
  have b := v.1.1 i hi
  have c := v.1.2 i hi
  rw [abs_le]
  change -_ ≤ p (Raw.edge K i.1 i.2 (Fin 2)).obj / a - _ ∧
    p (Raw.edge K i.1 i.2 (Fin 2)).obj / a - _ ≤ _
  constructor <;> linarith only [b,c]

lemma classification (R : Rows K w.B) (A : Menu K w.B)
    (star : Stock.Star w) (l r : ℕ) :
    let m := w.window.scale
    let I := (comparisons w).map (capRow m)
    let P := build A m (pad I) I
    let x := P.1*A^(pad I)
    let z := P.2
    let k := copies l r m (Fintype.card w.B) w.window.pairs.length I
    ∀ᶠ p in R.rows, pay p x ≤ pay p z ∧
      ((0 < pay p A ∧ Pass w (fun x => p x / pay p A)) ∨
        (l:ℝ)*pay p A + (r:ℝ)*label p id ≤ k * (pay p z - pay p x)) := by
  intro m
  let I := (comparisons w).map (capRow m)
  let N := pad I
  let P := build A m N I
  let x := P.1*A^N
  let z := P.2
  have hm : 2 ≤ (m:ℝ) * w.window.tol := w.window.large
  have pos : (0:ℝ) < m := by
    apply Nat.cast_pos.mpr
    by_contra! u
    simp [Nat.eq_zero_of_le_zero u] at hm
    norm_num at hm
  filter_upwards [limits R A m N I (cover I),pay_mul R P.1 (A^N),pay_pow R A N,
    star_bound R star m (by exact_mod_cast pos),pay_nonneg R A,R.laws.zero,pay_one R]
    with p step mul pow bound nn zero unit
  have base : pay p x = pay p P.1 + N*pay p A := mul.trans (congrArg (_ + ·) pow)
  have mono : pay p x ≤ pay p z := base.trans_le (sub_nonneg.mp step.1)
  have lim : ∀ u ∈ I, m * charge p u - (u.2.2:ℝ)*pay p A ≤ pay p z - pay p x :=
    fun u hu => (step.2 u hu).trans_eq (congrArg (pay p z - ·) base.symm)
  refine ⟨mono,?_⟩
  rcases lt_or_ge (pay p z - pay p x) (pay p A) with low|high
  · have pa := (sub_nonneg.mpr mono).trans_lt low
    refine Or.inl ⟨pa,pass_of_rows pa zero unit ?_⟩
    intro u hu
    let b := ⌈(m:ℝ) * u.2.2⌉
    have e : m*charge p u - (b:ℝ)*pay p A < pay p A :=
      (lim (capRow m u) (List.mem_map_of_mem hu)).trans_lt low
    have hi : (b:ℝ) < m*u.2.2+1 := Int.ceil_lt_add_one _
    apply (div_lt_iff₀ pa).mpr
    apply (mul_lt_mul_iff_right₀ pos).mp
    linarith only [e,mul_lt_mul_of_pos_right hi pa,mul_le_mul_of_nonneg_right hm pa.le]
  · right
    have span := bound nn high lim
    unfold copies
    push_cast
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left high (Nat.cast_nonneg _)) (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left span (Nat.cast_nonneg (α:=ℝ) r))

end FiniteStock
