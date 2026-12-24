-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Program.H17Demand

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

open Radial.Peak
variable {v : FinPlace K} {G : Filter (Money K)} {r : Cost K}
    {Z : Kit K} {h : ℝ} {F : Finset (Obj K S)} {Y : Obj K S}

open Tropical

variable {i j x y : Obj K S} {s : Cost K}

lemma signed_mul (v : FinPlace K) (nx : x ≠ 0) (ny : y ≠ 0) :
    signed v (x*y) = signed v x + signed v y := by
  obtain ⟨@⟨A,_,L,U⟩,rfl⟩ := x.exists_rep
  obtain ⟨@⟨B,_,M,V⟩,rfl⟩ := y.exists_rep
  obtain ⟨a,ha,ma⟩ := largest v U (Raw.obj_ne.mp nx)
  obtain ⟨b,hb,mb⟩ := largest v V (Raw.obj_ne.mp ny)
  have e : topOrder v (Raw.of (L.prod M) (tmul U V)).obj =
      topOrder v (Raw.of L U).obj + topOrder v (Raw.of M V).obj := by
    rw [highest v L U a ma,highest v M V b mb,highest v (L.prod M) _ (a,b)]
    · change WithZero.log (v.reading (U a * V b)) = _
      apply le_antisymm <;> apply WithZero.exp_le_exp.mp <;>
        rw [WithZero.exp_log (by simpa using mul_ne_zero ha hb),WithZero.exp_add,
          WithZero.exp_log (by simpa using ha),WithZero.exp_log (by simpa using hb),map_mul]
    · intro t
      change v.reading (U t.1 * V t.2) ≤ v.reading (U a * V b)
      rw [map_mul,map_mul]
      exact mul_le_mul' (ma _) (mb _)
  unfold signed
  rw [show (Raw.of L U).obj * (Raw.of M V).obj = (Raw.of (L.prod M) (tmul U V)).obj from rfl,
    e,Int.cast_add,add_mul]

lemma signed_one (v : FinPlace K) : signed v (1 : Obj K S) = 0 := by
  have t := signed_mul v (one_ne_zero (α:=Obj K S)) one_ne_zero
  rw [mul_one] at t
  linarith

lemma signed_pow (v : FinPlace K) (nx : x ≠ 0) (n : ℕ) :
    signed v (x^n) = n * signed v x := by
  induction n with
  | zero => simp [signed_one]
  | succ n ih =>
    rw [pow_succ,signed_mul v (pow_ne_zero n nx) nx,ih,Nat.cast_succ,add_mul,one_mul]

/-- Subtract the known log norm before using the same multiplicity
calculus as for the geometric comparisons. -/
def Backed (G : Filter (Money K)) (v : FinPlace K) (x : Obj K S) (r : Cost K) :=
  Credit G v x (fun p => r p + signed v x)

lemma Backed.enter (base : G ≤ inCurrency Z) (nx : x ≠ 0) (ny : y ≠ 0)
    (given : Backed G v y r) :
    Backed G v (x*y) (fun p => r p + height x p) := by
  apply (Credit.enter base nx given).weaken
  exact Eventually.of_forall fun p => by rw [signed_mul v nx ny];linarith

omit [NumberField K] in
lemma active (live : ∀ i ∈ F, i ≠ 0) (a : Obj K S → ℕ) :
    word F a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (live i hi)

/-- A missing letter was inserted just for this step. Project at a
largest entry to cancel its entire log norm, even for a repeated letter. -/
lemma restore (base : G ≤ inCurrency Z) (live : ∀ i ∈ F, i ≠ 0) (ny : Y ≠ 0)
    (a : Obj K S → ℕ) (hi : i ∈ F)
    (q : Backed G v (i * (word F (pop a i) * Y)) r) :
    Backed G v (word F a * Y) r := by
  by_cases pos : 0 < a i
  · rwa [←mul_assoc,mul_comm i,←push_word _ _ hi,push_pop a pos] at q
  have zero : a i = 0 := Nat.eq_zero_of_not_pos pos
  have kept : pop a i = a := by rw [pop,show a i-1 = a i by omega,Function.update_eq_self]
  rw [kept] at q
  apply (Credit.leave base (live i hi) q).weaken
  exact Eventually.of_forall fun p => by
    rw [signed_mul v (live i hi) (mul_ne_zero (active live a) ny)]
    linarith

def toll (v : FinPlace K) (u : Instruction Z S) (p : Money K) (j : Obj K S) :=
  signed v j - signed v u.out + (if u.bit then price S p else 0)

def offered (v : FinPlace K) (ops : Finset (Instruction Z S)) (p : Money K)
    (i : Obj K S) (t : Finset (Obj K S)) (c : Obj K S → ℝ) :=
  ∃ u ∈ ops, u.place = v ∧ u.out = i ∧ t = {u.left,u.right} ∧ c = toll v u p

lemma asPrice {ops : Finset (Instruction Z S)} (live : ∀ i ∈ F, i ≠ 0)
    (p : Money K) (a : Obj K S → ℕ)
    (ok : Units.Accurate F (fun i => height i p) h (offered v ops p) a) :
    Valid Z v F ops p (quoteAt v h a) h := by
  refine ⟨fun i hi => ?_,fun i hi j hj hij => ?_,?_⟩
  · have e := (ok.cap i hi).le
    unfold Units.quote at e
    unfold quoteAt
    linarith
  · have e := (ok.prod i hi j hj hij).le
    unfold Units.quote at e
    unfold quoteAt
    rw [signed_mul v (live i hi) (live j hj)]
    convert e using 2
    ring
  intro u hu place ho hl hr
  obtain ⟨j,hj,low⟩ := ok.replace u.out ho {u.left,u.right} (Finset.insert_subset hl (Finset.singleton_subset_iff.mpr hr))
    (toll v u p) ⟨u,hu,place,rfl,rfl,rfl⟩
  have e : quoteAt v h a j ≤ max (quoteAt v h a u.left) (quoteAt v h a u.right) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  unfold Units.quote toll at low
  unfold quoteAt at *
  linarith only [e,low]

lemma combine (base : G ≤ inCurrency Z) (u : Instruction Z S)
    (place : u.place = v) (hy : Y ≠ 0)
    (ho : u.out ≠ 0) (hl : u.left ≠ 0) (hr : u.right ≠ 0)
    (left : Backed G v (u.left*Y) (fun p => r p - toll v u p u.left))
    (right : Backed G v (u.right*Y) (fun p => r p - toll v u p u.right)) :
    Backed G v (u.out*Y) r := by
  subst v
  apply (u.valid base Y left right).weaken
  refine Eventually.of_forall fun p => ?_
  rw [signed_mul _ hl hy,signed_mul _ hr hy,signed_mul _ ho hy]
  unfold toll
  split_ifs <;> simp only [add_zero] <;> rw [max_def] <;> split <;> linarith

lemma full (base : G ≤ inCurrency Z) (v : FinPlace K)
    (live : ∀ i ∈ F, i ≠ 0) (hx : x ≠ 0)
    (k : ℕ) (a : Obj K S → ℕ) :
    Backed G v (word F a * x^k)
      (fun p => (k:ℝ)*height x p + ∑ i ∈ F, (a i:ℝ)*height i p) := by
  have grow (i : Obj K S) (hi : i ≠ 0) (Y : Obj K S) (b : Cost K)
      (ny : Y ≠ 0) (ok : Backed G v Y b) (n : ℕ) :
      Backed G v (i^n * Y) (fun p => b p + (n:ℝ)*height i p) := by
    induction n with
    | zero => simpa using ok
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      convert Backed.enter base hi (mul_ne_zero (pow_ne_zero n hi) ny) ih using 1
      ext p
      rw [Nat.cast_succ]
      ring
  have start : Backed G v (x^k) (fun p => (k:ℝ)*height x p) := by
    have b0 : Backed G v (1:Obj K S) (fun _ => 0) := by
      simpa [Backed,signed_one] using unit (S:=S) v base
    simpa using grow x hx 1 (fun _ => 0) one_ne_zero b0 k
  have every (t : Finset (Obj K S)) (sub : t ⊆ F) :
      Backed G v (word t a * x^k)
        (fun p => (k:ℝ)*height x p + ∑ i ∈ t, (a i:ℝ)*height i p) := by
    induction t using Finset.induction_on with
    | empty => simpa [word] using start
    | insert i t ni ih =>
      rw [Finset.insert_subset_iff] at sub
      have nz : word t a * x^k ≠ 0 :=
        mul_ne_zero (active (fun j hj => live j (sub.2 hj)) a) (pow_ne_zero k hx)
      simpa only [word,Finset.prod_insert ni,Finset.sum_insert ni,mul_assoc,add_assoc,
        add_left_comm,add_comm] using grow i (live i sub.1) _ _ nz (ih sub.2) (a i)
  exact every F (Finset.Subset.refl _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
