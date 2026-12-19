module
public import RH.Prices.Program.H17Local

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

open Radial.Peak
variable {v : FinPlace K} {G : Filter (Money K)} {x : Obj K S} {r s : Cost K}
    {Z : Kit K} {h : ℝ} {L : Obj K S → ℕ} {F : Finset (Obj K S)}

def allowance (F : Finset (Obj K S)) (h : ℝ) (L : Obj K S → ℕ) :=
  ∑ i ∈ F, ((L i:ℝ)+4*h)^2/(4*h)

def ordinaryPrice (v : FinPlace K) (F : Finset (Obj K S)) (a : Obj K S → ℕ) (p : Money K) :=
  ∑ i ∈ F, (a i:ℝ) * (height i p + signed v i)

lemma plain (base : G ≤ paper Z) (v : FinPlace K)
    (live : ∀ i ∈ F, i ≠ 0)
    (a : Obj K S → ℕ) :
    Credit G v (word F a) (ordinaryPrice v F a) := by
  have grow (i) (hi : i ∈ F) (Y : Obj K S) (b : Cost K)
      (ok : Credit G v Y b) (n : ℕ) :
      Credit G v (i^n * Y) (fun p => (n:ℝ)*(height i p + signed v i) + b p) := by
    induction n with
    | zero => simpa using ok
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      apply (Credit.enter base (live i hi) ih).weaken
      exact Eventually.of_forall fun p => by rw [Nat.cast_succ]; linarith
  have full (s : Finset (Obj K S)) (sub : s ⊆ F) :
      Credit G v (word s a) (fun p => ordinaryPrice v s a p) := by
    induction s using Finset.induction_on with
    | empty => simpa [word,ordinaryPrice] using unit (S:=S) v base
    | insert i s ni ih =>
      rw [Finset.insert_subset_iff] at sub
      simpa only [word,ordinaryPrice,Finset.prod_insert ni,Finset.sum_insert ni] using
        grow i sub.1 (word s a) _ (ih sub.2) (a i)
  exact full F (Finset.Subset.refl _)

/-- The fixed penalty pays the ordinary price of every auxiliary word.
The same estimate applies to the column x and to all other columns. -/
lemma initial (base : G ≤ paper Z) (v : FinPlace K) (hp : 0 < h)
    (live : ∀ i ∈ F, i ≠ 0)
    (small : ∀ᶠ p in G, ∀ i ∈ F, height i p ≤ L i) :
    band G v F 1 h (fun _ => allowance F h L) := by
  intro a
  rw [mul_one]
  apply (plain base v live a).weaken
  filter_upwards [small] with p bound
  rw [ordinaryPrice,allowance,fee,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have sq : (a i:ℝ) * ((L i:ℝ)+4*h) - h * (a i:ℝ)^2 ≤ ((L i:ℝ)+4*h)^2/(4*h) := by
    rw [le_div_iff₀ (by positivity : 0 < 4*h)]
    linarith only [sq_nonneg (2*h*(a i:ℝ) - ((L i:ℝ)+4*h))]
  unfold bias
  linarith only [sq,mul_le_mul_of_nonneg_left (bound i hi) (Nat.cast_nonneg (α:=ℝ) (a i))]

/-- Keep the number of target copies separate from the multiplicities
in the auxiliary word. An upper price bound transfers one copy
to that word. The increment of its quadratic cost is the slope plus h. -/
theorem upper_price (ops : Finset (Instruction Z S)) (base : G ≤ paper Z) (hp : 0 < h)
    (live : ∀ i ∈ F, i ≠ 0)
    (small : ∀ᶠ p in G, ∀ i ∈ F, height i p ≤ L i)
    (hx : x ∈ F) (T : Cost K) (D : ℝ) (ceiling : ∀ p, signed v x + T p ≤ D)
    (bad : ∀ᶠ p in G, ∀ j, Valid Z v F ops p (quoteAt v h j) h →
      quoteAt v h j x ≤ height x p - T p)
    (n : ℕ) : Credit G v (x^n)
      (fun p => allowance F h L + n * (height x p - T p + h)) := by
  let price (p : Money K) := height x p - T p + h
  let C := allowance F h L
  have copies (k : ℕ) : band G v F (x^k) h (fun p => C + k * price p) := by
    induction k with
    | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul,add_zero,C] using
        initial base v hp live small
    | succ k ih =>
      let r (p : Money K) := C + (↑(k+1:ℕ):ℝ)*price p
      suffices band G v F (x^(k+1)) h (fun p => r p + 0) by
        simpa only [add_zero,r] using this
      apply Radial.Peak.descend (fun t => band G v F (x^(k+1)) h (fun p => r p + t)) (D-h) 0 h hp
      · intro t ht a
        have q := Credit.enter base (live x hx) (ih a)
        rw [mul_left_comm,← pow_succ'] at q
        apply q.weaken
        refine Eventually.of_forall fun p => ?_
        simp only [r,Nat.cast_succ,price]
        linarith only [ceiling p,ht,hp]
      intro t ht prev a
      have next : band G v F (x^(k+1)) h (fun p => r p + t + h) := by
        simpa only [add_assoc] using prev
      have q := ih (push a x)
      rw [push_word _ _ hx,mul_assoc,← pow_succ'] at q
      apply settle
      filter_upwards [inspect ops base hp live next a,
        under (fun p => r p + t + fee F a h (bias v h)) q,
        bad.filter_mono (unpaid_le G v _ _)] with p valid old fault
      rw [fee_push _ _ _ _ hx] at old
      simp only [r,Nat.cast_succ,price] at old
      obtain ⟨j,eq,ok⟩ := valid
      linarith only [old,ht,eq _ hx,fault j ok]
  have pay := copies n (fun _ => 0)
  simpa only [word,Finset.prod_const_one,pow_zero,one_mul,C,price,fee,Nat.cast_zero,
    zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,Finset.sum_const_zero,add_zero] using pay

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
