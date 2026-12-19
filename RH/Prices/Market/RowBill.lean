module
public import RH.Prices.Market.RowBuy
public import RH.Prices.Purchases.BuyOffer

@[expose] public section
/-! A bill bounds any requested output of the printed program.
The price of its input is evaluated on the very same finite row. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open TensorHeight.Spool TensorHeight.Request
variable {K S T B : Type} [Field K] [NumberField K] [TensorHeight.Rows K]

def Bill {x : Obj K T} {a : ℝ} (r : Program x a)
    (q : InsertRows.Rows K T) (σ : ℝ) (b : Price K T → ℝ) :=
  ∀ (n : ℕ), 0 < n → ∀ t (i : (r.tree.rows n).I),
    (r.tree.rows n).obj (r.L.pow n) t i ≠ 0 →
    ∀ᶠ u in q.rows, u ((r.tree.rows n).obj (r.L.pow n) t i) +
      σ*((r.tree.rows n).grade t i : ℝ) ≤ n*b u

variable {x y : Obj K T} {a d σ : ℝ} {q : InsertRows.Rows K T} {b e : Price K T → ℝ}

lemma Bill.raise {r : Program x a} (h : Bill r q σ b) (l : a ≤ d)
    (k : ∀ᶠ u in q.rows, b u ≤ e u) : Bill (r.mono l) q σ e := by
  intro n hn t i nz
  filter_upwards [h n hn t i nz,k] with u b' e'
  exact b'.trans (mul_le_mul_of_nonneg_left e' (Nat.cast_nonneg n))

lemma Bill.join {r : Program x a} {s : Program y d}
    (h : Bill r q σ b) (k : Bill s q σ e) :
    Bill (r.mul s) q σ (fun u => b u + e u) := by
  rintro n hn t ⟨i,j⟩
  let a := r.tree.rows n
  let c := s.tree.rows n
  let u := a.obj (r.L.pow n) t i
  let v := c.obj (s.L.pow n) t j
  erw [merge_obj r.L s.L a c t i j]
  intro nz
  obtain ⟨nu,nv⟩ := mul_ne_zero_iff.mp nz
  filter_upwards [h n hn t i nu,k n hn t j nv,q.laws.mul nu nv] with w hh kk eq
  change w (u*v) = w u + w v at eq
  change w (u*v) + σ*((a.grade t i + c.grade t j : ℤ) : ℝ) ≤ n*(b w+e w)
  rw [eq,Int.cast_add,mul_add,mul_add,add_add_add_comm]
  exact add_le_add hh kk

lemma Bill.copies {r : Program x a} (h : Bill r q σ b) {m : ℕ} (hm : 0 < m) :
    Bill (r.pow hm) q σ (fun u => m*b u) := by
  intro n hn t i
  let a := r.tree.rows (m*n)
  erw [repeat_obj r.L m n a t i]
  intro nz
  filter_upwards [h (m*n) (Nat.mul_pos hm hn) t i nz] with u pay
  rwa [Nat.cast_mul,mul_comm (m:ℝ) _,mul_assoc] at pay

/-- The same program serves any integral multiple of a row, including the
binary grid with multiplier one. Finite places cost zero. -/
lemma plain (f : S → T) (r : Raw K S) (z : K) (hz : z ≠ 0) (a : ℝ)
    (integral : IntegralEntries (z • r.val))
    (arch : let := Fintype.ofFinite r.X
            LocalBound (.inr ()) (z • r.val) a) :
    ∃ R : Program (Obj.map f r.obj) (a / total K), ∀ (q : InsertRows.Rows K T) (σ : ℝ) (d : Price K T → ℝ),
      (∀ᶠ u in q.rows, u (Obj.map f r.obj) ≤ d u) → Bill R q σ d := by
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
  intro p w d fee n hn t i _
  change ∀ᶠ u in p.rows, u (((Raw.of L (z • r.val)).power n).obj) + w*((0:ℤ):ℝ) ≤ n*d u
  rw [Raw.power_obj]
  filter_upwards [fee,p.laws.res rel,p.laws.pow Y n] with v h g a
  change v Y ≤ _ at g
  change v (Y^n) = _ at a
  rw [Int.cast_zero,mul_zero,add_zero,a]
  exact mul_le_mul_of_nonneg_left (g.trans h) (Nat.cast_nonneg n)

lemma reserve (i : S → T) (x : Obj K S) :
    ∃ r : Program (Obj.map i x) ((Reserve.cost x:ℝ)/total K), ∀ (q : InsertRows.Rows K T) (σ : ℝ) (d : Price K T → ℝ),
      (∀ᶠ u in q.rows, u (Obj.map i x) ≤ d u) → Bill r q σ d := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  have hz : Reserve.denom r ≠ 0 :=
    (FiniteHeight.clears (Reserve.rational K) (Set.finite_range r.val).toFinset).1
  exact plain i r _ hz _ (Reserve.multiple r) (Reserve.arch r)


open Cube
lemma tile_product {I : Type} (x : I → Obj K T) (a : I → ℝ) (r : ∀ i, Program (x i) (a i))
    (F : Finset I) :
    ∃ R : Program (∏ i ∈ F, x i) (∑ i ∈ F, a i), ∀ (q : InsertRows.Rows K T) (σ : ℝ) (d : I → Price K T → ℝ),
      (∀ i, Bill (r i) q σ (d i)) → Bill R q σ (fun p => ∑ i ∈ F, d i p) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    let z := Raw.one K T
    let u : Program (1 : Obj K T) 0 := ⟨z.X,z.lay,z.val,.refl _,0,
      TensorHeight.Basis.plain (L:=z.lay) (v:=z.val) (a:=0)
        (fun _ => isIntegral_one) (fun _ => 0) (tax_const _).le
        (fun t => LocalBound.unit t)⟩
    refine ⟨u,?_⟩
    intro q σ d _ n _ t i _
    change ∀ᶠ w in q.rows, w (z.power n).obj + σ*((0:ℤ):ℝ) ≤ n*0
    rw [Raw.power_obj,show z.obj = 1 from rfl]
    filter_upwards [q.laws.one] with w h
    change w 1 = 0 at h
    simp [h]
  | @insert i F hi ih =>
    obtain ⟨R,prices⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine ⟨(r i).mul R,?_⟩
    intro q σ d h
    simp only [Finset.sum_insert hi]
    exact (h i).join (prices q σ d h)


/-- A nonzero entry is a one. Each factor contributes just one bit,
constant on its whole domain. Empty domains can only reduce the count. -/
private lemma bits_norm (r : Raw K S) {n : ℕ} (binary : BinaryProduct r.obj n) :
    let := Fintype.ofFinite r.X
    IntegralEntries r.val ∧ LocalBound (.inr ()) r.val (n*(1/2:ℝ)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨I,tI,le,F,e,b⟩ := binary
  choose D tD g h using b
  let R := Raw.pi fun i => Raw.label K (g i) (Fin 2)
  let := Fintype.ofFinite R.X
  have eq : r.obj = R.obj := by rw [e,Raw.pi_obj]; exact Finset.prod_congr rfl (fun i _ => h i)
  rcases Raw.obj_eq.mp eq with ⟨u,_,hu⟩|⟨zero,_⟩
  swap
  · rw [show r.val = 0 from zero]
    exact ⟨fun _ => isIntegral_zero,LocalBound.zero⟩
  rw [show r.val = R.val ∘ u from funext hu]
  let copy (a : I → Fin 2) : R.X := fun i _ => a i
  let A := Finset.univ.image copy
  have one {x : R.X} (hx : x ∈ A) : R.val x = 1 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    change ∏ i, shared (D i) (Fin 2) K (copy a i) = 1
    exact Finset.prod_eq_one fun i _ => ite_eq_left (fun _ _ => rfl)
  have zero (x : R.X) (_ : x ∈ Finset.univ) (hx : x ∉ A) : R.val x = 0 := by
    by_contra nz
    apply hx
    change (∏ i, shared (D i) (Fin 2) K (x i)) ≠ 0 at nz
    have flat (i : I) : ∃ a : Fin 2, ∀ j, a = x i j := by
      have ne := Finset.prod_ne_zero_iff.mp nz i (Finset.mem_univ _)
      cases isEmpty_or_nonempty (D i) with
      | inl empty => exact ⟨0,fun j => isEmptyElim j⟩
      | inr full =>
        have same : ∀ k j, x i k = x i j := by
          by_contra fail
          exact ne (ite_eq_right fail)
        exact ⟨x i full.some,same _⟩
    choose a ok using flat
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,funext fun i => funext (ok i)⟩
  constructor
  · intro x
    by_cases h : u x ∈ A
    · rw [Function.comp_apply,one h]
      exact isIntegral_one
    rw [Function.comp_apply,zero _ (Finset.mem_univ _) h]
    exact isIntegral_zero
  apply LocalBound.comap _ u
  simp only [LocalBound]
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (n:ℝ)*(1/2)*↑(2:ℕ) = n by push_cast; ring,Real.rpow_natCast]
  have bound : A.card ≤ 2^n := Finset.card_image_le.trans (by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) le)
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun x hx h => by rw [zero x hx h]; simp)]
  have val (i : R.X) (m : i ∈ A) : ‖Rows.arch K (R.val i)‖ ^ 2 = 1 := by rw [one m]; simp
  rw [Finset.sum_congr rfl val]
  simpa using (Nat.cast_le (α:=ℝ)).mpr bound

lemma scaffold (r : Raw K S) {n : ℕ} (binary : BinaryProduct r.obj n) (f : S → B) :
    ∃ R : Program (Obj.map f r.obj) ((n:ℝ)*((1/2:ℝ)/total K)),
      ∀ (p : InsertRows.Rows K B) (σ : ℝ) (d : Price K B → ℝ), (∀ᶠ u in p.rows, u (Obj.map f r.obj) ≤ d u) →
        Bill R p σ d := by
  obtain ⟨int,arch⟩ := bits_norm r binary
  rw [← mul_div_assoc]
  exact plain f r 1 one_ne_zero _ (by rwa [one_smul]) (by rwa [one_smul])


end FiniteStock
