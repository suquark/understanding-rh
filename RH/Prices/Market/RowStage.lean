module
public import RH.Prices.Market.RowBill
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open TensorHeight.Spool TensorHeight.Request
variable {K S T B : Type} [Field K] [NumberField K] [TensorHeight.Rows K]

open Multiplicative
variable {i : S → T} {J : ℕ} {U : Menu K T} {V : Menu K S} {a : ℝ}
variable (F : Programs U a)

def Paid (J : ℕ) (i : S → T) (V : Menu K S) :=
  ∀ p : InsertRows.Rows K S,
    ∃ (q : InsertRows.Rows K T) (σ : ℝ), 0 ≤ σ ∧ Leads p i q ∧
      ∀ z : U, Bill (F z) q σ (fun u => J*pay (u ∘ Obj.map i) V)

def bank (J : ℕ) : Submonoid (GradedTensor K T) where
  carrier := {z | z.1.2 ≠ 0 ∧
    ∀ (q : InsertRows.Rows K T) (σ : ℝ) (d : Price K T → ℝ), (∀ y : U, Bill (F y) q σ (fun u => J*d u)) →
      ∀ᶠ u in q.rows, u z.1.2 + σ*(toAdd z.2:ℤ) ≤ toAdd z.1.1 * d u}
  one_mem' := by
    refine ⟨one_ne_zero,fun q σ d _ => ?_⟩
    filter_upwards [q.laws.one] with u h
    change u 1 = 0 at h
    simp [h]
  mul_mem' := by
    rintro ⟨⟨n,x⟩,j⟩ ⟨⟨m,y⟩,k⟩ ⟨nx,h⟩ ⟨ny,g⟩
    refine ⟨mul_ne_zero nx ny,fun q σ d pay => ?_⟩
    filter_upwards [h q σ d pay,g q σ d pay,q.laws.mul nx ny] with u h g w
    change u (x*y) = u x + u y at w
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, Nat.cast_add,w]
    linarith only [h,g]


def tupleProgram (F : Programs U (J*a)) (l : ℕ) (hl : 0 < l) (w : Fin l → U) :
    {p : Program (∏ i, (w i).val) (↑(J*l:ℕ)*a) //
      ∀ (q : InsertRows.Rows K T) (σ : ℝ) (d : Price K T → ℝ), (∀ x : U, Bill (F x) q σ (fun u => J*d u)) →
        Bill p q σ (fun u => ↑(J*l:ℕ)*d u)} := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases e : l = 0
    · subst l
      rw [Fin.prod_univ_one,Nat.zero_add,mul_one]
      exact ⟨F (w 0),fun _ _ _ pay => pay _⟩
    let b := ih (Nat.pos_of_ne_zero e) (fun j => w j.succ)
    rw [Fin.prod_univ_succ,Nat.mul_succ,Nat.cast_add,add_mul,add_comm _ (J*a)]
    refine ⟨(F (w 0)).mul b.val,fun q σ d pay => ?_⟩
    simp only [add_mul,add_comm _ (J*d _)]
    exact (pay (w 0)).join (b.property q σ d pay)

theorem accepted [Fintype T] {F : Programs U (J*a)} (hj : 0 < J) (l : ℕ)
    (hl : 0 < l) (R : Raw K T) (h : (l,R.obj) ∈ Packets (U : Set _))
    {k : ℕ} (hk : 0 < k) : printable (bank F J) a (Nat.mul_pos hj hl) hk R := by
  let := Fintype.ofFinite R.X
  let := U.finite.fintype
  let order := Fintype.equivFin U
  let passes (w : Fin l → U) := let p := (tupleProgram F l hl w).val
    p.fits R.lay R.val (longer (p.degree R.lay) (Nat.mul_pos hj hl) hk)
  have hit : ∃ w : Fin l → U, Monotone (order ∘ w) ∧ passes w := by
    obtain ⟨x,hx,rel⟩ := h
    obtain ⟨v,hv,rfl⟩ := Set.mem_pow_iff_prod.mp hx
    let u : Fin l → U := fun i => ⟨v i,hv i⟩
    let e := Tuple.sort (order ∘ u)
    refine ⟨u ∘ e,Tuple.monotone_sort (order ∘ u),?_⟩
    apply Program.fits_of_res
    change (∏ i, v (e i)).Res _
    rwa [Equiv.prod_comp]
  obtain ⟨w,_,fits⟩ := hit
  let b := tupleProgram F l hl w
  refine ⟨_,b.val,?_,fits⟩
  intro r hr t i y ny rel
  refine ⟨ny,fun q σ d pay => ?_⟩
  filter_upwards [b.property q σ d pay r hr t i (rel.ne ny),q.laws.res rel] with u h e
  change u y + σ * _ ≤ ↑(r*(J*l))*d u
  rw [Nat.cast_mul r (J*l),mul_assoc (↑r:ℝ) ↑(J*l)]
  exact (add_le_add_left e _).trans h


theorem safe [Finite S] [Nonempty S] (cost : Paid F J i V)
    {m : ℕ} {x : Obj K S} (order : ∃ j : ℤ, 0 ≤ j ∧ issue m (Obj.map i x) j ∈ bank F J) :
    CertifiedSpan x ((V : Set (Obj K S))^m) := by
  let := Fintype.ofFinite S
  obtain ⟨j,hj,_,paid⟩ := order
  refine buy V i ?_
  intro p
  obtain ⟨q,σ,pos,ext,price⟩ := cost p
  refine ⟨q,ext,?_⟩
  have left : 0 ≤ σ*(j:ℝ) := mul_nonneg pos (by exact_mod_cast hj)
  filter_upwards [paid q σ (fun u => pay (u ∘ Obj.map i) V) price] with u h
  exact (le_add_of_nonneg_right left).trans h

variable {c e : ℕ} {f : S → T}
theorem of_stage [Finite S] [Nonempty S] [Finite T]
    (r : Raw K S) (V : Menu K S)
    (hc : 0 < c) (he : 0 < e) (hj : 0 < J) (hf : Function.Injective f)
    (F : Programs U (J * (-2 * (needed r c e:ℝ))))
    (paid : Paid F J f V) (sold : CertifiedSpan ((Obj.map f r.obj)^J) (U : Set (Obj K T))) :
    AtPrecision V 1 r.obj c e := by
  let : Nonempty T := Nonempty.map f inferInstance
  let := Fintype.ofFinite T
  obtain ⟨g,left⟩ := hf.hasLeftInverse
  have dim := needed_dim r (c:=c) (e:=e)
  obtain ⟨L,hL,B,sub,τ,hit⟩ := Direct.first_table r left hj dim sold (P:=bank F J) (fun l hl R h hk => accepted hj l hl R h hk)
  refine Direct.finish r V hc he hL hit ?_
  intro m y hy hm
  exact safe F paid (sub m y hy)


end FiniteStock
