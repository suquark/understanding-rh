-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Program.H17Local

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

open Radial.Peak
variable {v : FinPlace K} {G : Filter (Money K)} {x : Obj K S} {r s : Cost K}
    {Z : Kit K} {h : ℝ} {L : Obj K S → ℕ} {F : Finset (Obj K S)}

def allowance (F : Finset (Obj K S)) (h : ℝ) (L : Obj K S → ℕ) :=
  ∑ i ∈ F, (L i:ℝ)^2/(4*h)

open Tropical

variable {ops : Finset (Instruction Z S)} {k d : ℕ} {a : Obj K S → ℕ}

/-- Transfer a copy of x to the auxiliary word, with no separate price. -/
def ticket (v : FinPlace K) (ops : Finset (Instruction Z S)) (F : Finset (Obj K S))
    (x : Obj K S) (p : Money K) :=
  Units.Replacement F (fun i => height i p) (height x p)
    (fun i t => i = x ∧ t = 0) (offered v ops p)

omit [NumberField K] in
lemma givenCase (G : Filter (Money K)) (P : Money K → Prop) :
    ∀ᶠ p in G ⊓ Filter.principal {p | P p}, P p :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

omit [NumberField K] in
lemma prepend (F : Finset (Obj K S)) (Y : Obj K S) (a : Obj K S → ℕ)
    {i} (hi : i ∈ F) : word F (push a i) * Y = i * (word F a * Y) := by
  rw [push_word _ _ hi,mul_comm _ i,mul_assoc]

set_option maxHeartbeats 1500000 in
/-- The depth bound is uniform in p. At each node there are only
finitely many permitted instructions. Take the union of the finite
families obtained on the sets where each instruction applies. -/
theorem realize (live : ∀ i ∈ F, i ≠ 0) (hx : x ∈ F)
    (base : G ≤ inCurrency Z)
    (trees : ∀ᶠ p in G, ticket v ops F x p k a d (r p)) :
    Backed G v (word F a * x^k) r := by
  induction d generalizing k a G r with
  | zero =>
    apply (show Credit _ _ _ _ from full base v live (live _ hx) k a).weaken
    filter_upwards [trees] with p ok
    cases ok with
    | pay c => exact add_le_add_left c _
  | succ d ih =>
    let D (p : Money K) := r p + signed v (word F a * x^k)
    let R := unpaid G v (word F a * x^k) D
    let T (p : Money K) := ticket v ops F x p
    have nx := live x hx
    have ny := pow_ne_zero k nx
    have stop : ∀ᶠ p in R, ¬ ((k:ℝ)*height x p + ∑ i ∈ F, (a i:ℝ)*height i p ≤ r p) := by
      apply absent
      apply (show Credit _ _ _ _ from full (inf_le_left.trans base) v live nx k a).weaken
      filter_upwards [givenCase G _] with p h
      exact add_le_add_left h _
    have load : ∀ᶠ p in R, k ≠ 0 → ¬ T p (k-1) (push a x) d (r p) := by
      by_cases nz : k = 0
      · exact Eventually.of_forall fun _ h => False.elim (h nz)
      apply Eventually.mono _ (fun p (e : ¬T p (k-1) (push a x) d (r p)) _ => e)
      apply absent
      change Backed _ _ _ _
      have recov := ih (k:=k-1) (a:=push a x) (r:=r) (inf_le_left.trans base)
        (givenCase G (fun p => T p (k-1) (push a x) d (r p)))
      rwa [push_word _ _ hx,mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)] at recov
    have pop1 : ∀ᶠ p in R, ∀ i ∈ F, ¬ T p k (pop a i) d (r p - height i p) := by
      apply (eventually_all_finset F).mpr
      intro i hi
      apply absent
      apply restore (inf_le_left.trans base) live ny a hi (r:=r)
      have recov := ih (k:=k) (a:=pop a i) (r:=fun p => r p - height i p)
        (inf_le_left.trans base) (givenCase G (fun p => T p k (pop a i) d (r p-height i p)))
      simpa only [sub_add_cancel] using Backed.enter (inf_le_left.trans base) (live i hi)
        (mul_ne_zero (active live _) ny) recov
    have separate : ∀ᶠ p in R, ∀ i ∈ F, ∀ j ∈ F, i*j ∈ F →
        ¬ T p k (push (push (pop a (i*j)) i) j) d (r p) := by
      apply (eventually_all_finset F).mpr
      intro i hi
      apply (eventually_all_finset F).mpr
      intro j hj
      by_cases hij : i*j ∈ F
      · apply Eventually.mono _ (fun p (e : ¬ T p k (push (push (pop a (i*j)) i) j) d (r p)) _ => e)
        apply absent
        apply restore (inf_le_left.trans base) live ny a hij (r:=r)
        have recov := ih (k:=k) (a:=push (push (pop a (i*j)) i) j) (r:=r)
          (inf_le_left.trans base) (givenCase G _)
        rwa [prepend _ _ _ hj,prepend _ _ _ hi,←mul_assoc,mul_comm j i] at recov
      · exact Eventually.of_forall fun _ h => (hij h).elim
    have join : ∀ᶠ p in R, ∀ i ∈ F, ∀ j ∈ F, i*j ∈ F →
        ¬ T p k (push (pop (pop a i) j) (i*j)) d (r p) := by
      apply (eventually_all_finset F).mpr
      intro i hi
      apply (eventually_all_finset F).mpr
      intro j hj
      by_cases hij : i*j ∈ F
      · apply Eventually.mono _ (fun p (e : ¬ T p k (push (pop (pop a i) j) (i*j)) d (r p)) _ => e)
        apply absent
        apply restore (inf_le_left.trans base) live ny a hi (r:=r)
        rw [mul_left_comm]
        apply restore (inf_le_left.trans base) live (mul_ne_zero (live i hi) ny) _ hj
        have recov := ih (k:=k) (a:=push (pop (pop a i) j) (i*j)) (r:=r)
          (inf_le_left.trans base) (givenCase G _)
        rw [prepend _ _ _ hij] at recov
        convert recov using 1
        ac_rfl
      · exact Eventually.of_forall fun _ h => (hij h).elim
    have choose : ∀ᶠ p in R, ∀ u ∈ ops, u.place = v → u.out ∈ F → u.left ∈ F → u.right ∈ F →
        ¬ (∀ j ∈ ({u.left,u.right} : Finset (Obj K S)),
          T p k (push (pop a u.out) j) d (r p - toll v u p j)) := by
      apply (eventually_all_finset ops).mpr
      intro u hu
      let P (p : Money K) := ∀ j ∈ ({u.left,u.right} : Finset (Obj K S)),
          T p k (push (pop a u.out) j) d (r p - toll v u p j)
      by_cases act : u.place = v ∧ u.out ∈ F ∧ u.left ∈ F ∧ u.right ∈ F
      · obtain ⟨e,ho,hl,hr⟩ := act
        apply Eventually.mono _ (fun p (q : ¬P p) _ _ _ _ => q)
        apply absent
        apply restore (inf_le_left.trans base) live ny a ho (r:=r)
        apply combine (inf_le_left.trans base) u e (mul_ne_zero (active live _) ny)
          (live _ ho) (live _ hl) (live _ hr)
        · rw [←prepend _ _ _ hl]
          exact ih (inf_le_left.trans base) ((givenCase G P).mono fun _ h => h _ (by simp))
        · rw [←prepend _ _ _ hr]
          exact ih (inf_le_left.trans base) ((givenCase G P).mono fun _ h => h _ (by simp))
      · exact Eventually.of_forall fun _ e o l r => (act ⟨e,o,l,r⟩).elim
    apply settle
    filter_upwards [trees.filter_mono (unpaid_le G v _ D),stop,load,pop1,separate,join,choose]
        with p ok stop load pop1 separate join choose
    cases ok with
    | pay c => exact stop c
    | load hi ht next =>
      obtain ⟨rfl,rfl⟩ := ht
      exact load (Nat.succ_ne_zero _) (by rw [sub_zero] at next; exact next)
    | remove hi next => exact pop1 _ hi next
    | split hi hj hij next => exact separate _ hi _ hj hij next
    | join hi hj hij next => exact join _ hi _ hj hij next
    | branch hi sub rule next =>
      obtain ⟨u,hu,e,rfl,rfl,rfl⟩ := rule
      exact choose _ hu e hi (sub (by simp)) (sub (by simp)) next

theorem upper_price (ops : Finset (Instruction Z S)) (base : G ≤ inCurrency Z) (hp : 0 < h)
    (live : ∀ i ∈ F, i ≠ 0)
    (small : ∀ᶠ p in G, ∀ i ∈ F, height i p ≤ L i)
    (hx : x ∈ F) (T : Cost K) (D : ℝ) (ceiling : ∀ p, signed v x + T p ≤ D)
    (bad : ∀ᶠ p in G, ∀ j, Valid Z v F ops p (quoteAt v h j) h →
      quoteAt v h j x ≤ height x p - T p)
    (n : ℕ) : Credit G v (x^n)
      (fun p => allowance F h L + n * (height x p - T p + h)) := by
  let m := ⌈(D-h)/h⌉₊
  let q (p : Money K) := height x p - T p + h - signed v x
  have enough (p : Money K) : height x p ≤ q p + m*h := by
    have b := (div_le_iff₀ hp).mp (show (D-h)/h ≤ m from Nat.le_ceil _)
    unfold q
    linarith only [b,ceiling p]
  have paid : Backed G v (word F (fun _ => 0) * x^n)
      (fun p => n*q p + allowance F h L) := by
    apply realize (ops:=ops) (d:=n*(m+1)) live hx base
    filter_upwards [small,bad] with p caps fault
    apply Units.build (L:=fun i => (L i:ℝ)) hp caps _ n m (enough p)
    intro a ok
    refine ⟨x,hx,0,⟨rfl,rfl⟩,?_⟩
    have ub := fault a (asPrice live p a ok)
    unfold Units.quote q
    unfold quoteAt at ub
    linarith
  unfold Backed at paid
  rw [show word F (fun _ => 0) = 1 by simp [word],one_mul] at paid
  apply paid.weaken
  refine Eventually.of_forall fun p => ?_
  rw [signed_pow _ (live _ hx)]
  unfold q
  exact le_of_eq (by ring)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
