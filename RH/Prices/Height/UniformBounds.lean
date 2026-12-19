module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Weights
public import RH.Tensor.Comparison.Menu
public import RH.Tensor.Cost.Labels

/-!
# Uniform bounds for powers of a family of tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Filter
open scoped Classical Pointwise
variable {K S : Type} [Field K] [Finite S] [Nonempty S]
  {x : Obj K S}

/-- The same purchase is used at every height and precision.
Its cost per unit length is determined by m alone. -/
def Bought (V : Menu K S) (m : ℕ) (x : Obj K S) : Prop :=
  ∃ h : ℕ, CertifiedSpan (x^(h+1))
    ((V : Set (Obj K S))^(m*(h+1)) * {(coin K S)^h})

omit [Nonempty S] in
lemma Bought.zero (V : Menu K S) (m : ℕ) : Bought V m 0 := by
  refine ⟨0,?_⟩
  rw [zero_pow (by positivity)]
  exact CertifiedSpan.zero _

/-- Each of h labels costs one bit, the initial comparison costs
one more, and the total length is m*(h+1). -/
lemma Bought.block {m : ℕ} {V : Menu K S} (offer : Bought V m x)
    (hm : 0 < m) {c : ℕ} (hc : 0 < c) :
    AtPrecision V m x c m := by
  obtain ⟨h,test⟩ := offer
  let d := h+1
  have hd : 0 < d := Nat.succ_pos h
  let M := m*d
  have hm' : 0 < M := Nat.mul_pos hm hd
  obtain ⟨A,sa,J,hJ,τ,checks⟩ := test (c*M) 1 (by positivity) one_pos
  rw [Nat.cast_mul,Nat.cast_one,div_one,one_mul] at checks
  have atM : Runs (pad M A) (m*(d*J)) (x^(d*J)) c (1/M) τ := by
    have g := Runs.dilate (c:=(c:ℝ)) (b:=1/(M:ℝ)) hm'
      (checks.weaken le_rfl (div_mul_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)).ge)
    rw [pow_mul, ← Nat.mul_assoc]
    exact g
  have one (i : ℕ) (y : Obj K S) (e : (i,y) ∈ pad M A) (hi : 0 < i) :
      Single (Packets (V : Set (Obj K S))) i y ((h:ℝ)/M * i) := by
    obtain ⟨⟨i,y⟩,hy,e⟩ := e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨u,hu,ru⟩ := sa hy
    change u ∈ ((V : Set (Obj K S)) ^ (m*d) * {(coin K S)^h}) ^ i at hu
    rw [mul_pow,Set.singleton_pow,← pow_mul,← pow_mul] at hu
    obtain ⟨z,hz,_,rfl,rfl⟩ := hu
    change Single _ (M*i) y (h / (M:ℝ) * ↑(M*i))
    rw [Nat.cast_mul M i, ← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    simpa only [Nat.cast_mul] using (coin_bits (V:=(V : Set (Obj K S))) hi hz ru)

  obtain ⟨B,sb,whole⟩ := atM.of_fixed one
  have cheap : 1/(M:ℝ) + h/M ≤ 1/m := by
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
    unfold M d
    rw [one_mul,add_comm,mul_comm,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact ⟨B,sb,d*J,Nat.mul_pos hd hJ,τ,whole.weaken le_rfl cheap⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S T : Type} [Field K] [NumberField K] [Rows K]

open Filter
open scoped Pointwise

namespace Spool

open Multiplicative

variable {a : ℝ} {J : ℕ} {U : Menu K T}

abbrev Programs (U : Menu K T) (a : ℝ) :=
  ∀ x : U, Program x.val a

/-- The tested power may depend on the chosen program.
It is fixed before the output table is assembled. -/
def printable [Fintype T] (P : Submonoid (GradedTensor K T)) (a : ℝ)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (R : Raw K T) : Prop :=
  let := Fintype.ofFinite R.X
  ∃ x, ∃ u : Program x (n*a), u.accepted n P ∧
    u.fits R.lay R.val (longer (u.degree R.lay) hn hk)

variable {f : S → T}

/-- The inventory still uses unit J. If the purchase gives d copies,
carry their full length J*d through the issue and the retraction. -/
theorem first_table [Fintype T] [Nonempty T] {g : T → S} {k : ℕ}
    (r : Raw K S) (left : Function.LeftInverse g f)
    (hj : 0 < J) (hdim : 1 + 2 * bits r.X ≤ (k:ℝ))
    (wide : 2*k ≤ J) (sold : Bought U 1 ((Obj.map f r.obj)^J))
    {P : Submonoid (GradedTensor K T)}
    (pay : ∀ l (hl : 0 < l) (R : Raw K T), (l,R.obj) ∈ Packets (U : Set _) →
      ∀ hk : 0 < 8*k, printable P (-2*(k:ℝ)) (Nat.mul_pos hj hl) hk R) :
    ∃ L : ℕ, 0 < L ∧ ∃ B : Alpha K S,
      (∀ m y, (m,y) ∈ B → ∃ j : ℤ, 0 ≤ j ∧ issue m (Obj.map f y) j ∈ P) ∧
      ∃ τ, Runs B L (r.obj^L) k (1/k) τ := by
  have hk : (0:ℝ) < k := by linarith only [hdim,bits_nonneg r.X]
  have hsmall : 1 / (k:ℝ) ≤ 1 := (div_le_iff₀ hk).mpr (by
    rw [one_mul]; linarith only [bits_nonneg r.X, hdim])
  have room : -2*(k:ℝ) + (1/(k:ℝ))/2 + k + 2 * bits r.X ≤ 0 := by
    linarith only [hsmall,hdim]
  have h8 : (8:ℝ) ≤ (1/k:ℝ) * ↑(8*k : ℕ) := by
    push_cast
    exact le_of_eq (by field_simp)
  have bound : 1/(1:ℝ) ≤ 1/(k:ℝ)/2*J := by
    have a : (2:ℝ)*k ≤ J := by exact_mod_cast wide
    field_simp
    linarith
  obtain ⟨A,sa,d,hd,τ,t⟩ := sold.block one_pos (Nat.mul_pos (Nat.cast_pos.mp hk) hj)
  rw [Nat.cast_one] at t
  rw [Nat.cast_mul,one_mul] at t
  have ok := t.weaken le_rfl bound
  let plus := t.finite.inter_of_left {q | 0 < q.1}
  let Z : Alpha K T := (fun j => (J*j.1,j.2)) '' (A ∩ {q | 0 < q.1})
  have zs : Z.Finite := plus.image _
  have hp : 0 < k := by exact_mod_cast hk
  have rate : 0 < 8*k := by positivity
  have valid : ∀ j ∈ Z, ∃ hn : 0 < j.1, ∀ R : Raw K T, R.obj = j.2 →
      printable P (-2*(k:ℝ)) hn rate R := by
    rintro _ ⟨y,⟨m,h⟩,rfl⟩
    refine ⟨Nat.mul_pos hj h,fun R eq => pay y.1 h R ?_ rate⟩
    rw [eq]
    exact sa m
  choose R repr using (fun j : Z => j.val.2.exists_rep)
  choose pos send using (fun j : Z => valid j.val j.property)
  choose x u billed hits using (fun j : Z => send j (R j) (repr j))
  obtain ⟨D,cost,validRows,bill⟩ := stock rate zs pos R repr x u billed hits
  let B := available D
  refine ⟨J*d,Nat.mul_pos hj hd,B.pre f,?_,?_⟩
  · intro m y h
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
    exact selected.valid (fun z hz => (validRows t z hz).2) ht
  refine ⟨issueStart (J*d) cost (Fintype.card (LocalIndex K)) (8*k) τ,Runs.pull left ?_⟩
  rw [map_pow]
  refine Runs.issue bill (fun t z hz e => ((validRows t z hz).1.ne' e).elim) (r.map f) hk rate h8 (Nat.mul_pos hj hd) room ?_
  simpa only [Z,pad,Raw.map_obj,pow_mul] using
    (Runs.dilate (c:=(k:ℝ)) (b:=1/(k:ℝ)/2) hj ok.trim)

end Spool

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
