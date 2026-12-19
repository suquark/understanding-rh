module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Rules.Defs
public import RH.Prices.Rules.Basic
public import RH.Prices.Rules.Soft
import RH.Prices.Rules.Basic

/-! # Copying a jointly readable letter by a single finite restriction

Let r = 1 + |P| + |Q|, where P is the nonempty set of old readings and Q
is the list of requested new readings. A block of k² letters from q symbols
needs at most q^(k²) * C^k common indices, where C depends only on q,r.
The target carries the old letter at every site of Q and an independent
letter shared on P. Positions in the two lists may coincide.

The quadratic identities in Geom Proposition 5.2 are tested by integer
sums. The finite signed test below replaces specialization in this step. -/

/- Integer single-shift test reused from parallel-e3j/SignedBits.lean. -/
/- The zero-sum table over one prime power, including arbitrary tensor powers.
No character values or scalar extension enter this integer identity. -/
@[expose] public section
namespace SquareCopy
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime] {e : ℕ} {ι : Type} [Fintype ι]
local notation "A" => ZMod (p^(e+1))
private theorem shift (t : A) (ht : t ≠ 0) :
    ∃ u : A, t*u = ((p^e : ℕ) : A) := by
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow (Fact.out : Nat.Prime p)).mp
    (Nat.gcd_dvd_right t.val (p^(e+1)))
  have ke : k ≤ e := by
    by_contra! h
    have eq : k=e+1 := by omega
    rw [eq] at he
    have dv := Nat.gcd_dvd_left t.val (p^(e+1))
    rw [he] at dv
    exact ht ((ZMod.natCast_zmod_val t).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr dv))
  obtain ⟨u,hu⟩ := pow_dvd_pow p ke
  refine ⟨t⁻¹ * (u : ℕ), ?_⟩
  rw [← mul_assoc, ZMod.mul_inv_eq_gcd, he, ← Nat.cast_mul, ← hu]

def sign (p e : ℕ) [Fact p.Prime] (r : A) : ℤ :=
  (if r = 0 then 1 else 0) - (if r = ((p^e : ℕ) : A) then 1 else 0)

def read (a t : ι → A) : A := ∑ i, t i * a i

variable [DecidableEq ι]

theorem orthogonal (t : ι → A) :
    (∑ a : ι → A, sign p e (read a t)) =
    if t = 0 then ((p^(e+1) : ℕ) : ℤ) ^ Fintype.card ι else (0 : ℤ) := by
  classical
  by_cases ht : t = 0
  · have hp : ((p^e : ℕ) : A) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (pow_pos (Fact.out : Nat.Prime p).pos e)
        (pow_lt_pow_right₀ (Fact.out : Nat.Prime p).one_lt (Nat.lt_succ_self _))
    push_cast at hp
    simp [ht, sign, read, Ne.symm hp, ZMod.card]
  obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨u,hu⟩ := shift (t i) hi
  let b : ι → A := fun j => if i = j then u else 0
  have hb : read b t = ((p^e : ℕ) : A) := by simp [read,b,hu]
  have trans (a : ι → A) : read (a+b) t = read a t + ((p^e : ℕ) : A) := by
    rw [← hb]
    simp [read,mul_add,Finset.sum_add_distrib]
  simp only [ite_eq_right ht,sign,Finset.sum_sub_distrib,sub_eq_zero]
  apply Fintype.sum_equiv (Equiv.addRight b)
  intro a
  simp [trans]

end SquareCopy
end

/- Integer positions are vectors of k digits, each below m. A common old
letter h is visible separately at every site of P. Only the u_i are private. -/
@[expose] public section
namespace SquareCopy
abbrev Word (k m : ℕ) := Fin k → Fin m

variable {k m : ℕ} {P Q R : Type} [Fintype P] [Fintype Q] [Fintype R]

def dot (v x : Word k m) := ∑ j, (v j : ℕ) * (x j : ℕ)

theorem dot_lt (v x : Word k m) : dot v x < k*m^2+1 := by
  have h : dot v x ≤ ∑ _ : Fin k, m^2 := by
    unfold dot
    exact Finset.sum_le_sum fun j _ => by
      rw [pow_two]
      exact Nat.mul_le_mul (v j).isLt.le (x j).isLt.le
  simpa using Nat.lt_succ_of_le h

def drift (x : Word k m) (u : R → Word k m) (j : Fin k) : ℤ :=
  ∑ i, ((u i j : ℕ) - (x j : ℤ))

def mass (x : Word k m) (u : R → Word k m) : ℤ :=
  ∑ i, ((dot (u i) (u i) : ℤ) - dot x x)

def mixed (h x : Word k m) (u : R → Word k m) : ℤ :=
  ∑ i, ((dot h (u i) : ℤ) - dot h x)

def inner (h : Word k m) (s : Fin k → ℤ) := ∑ j, (h j : ℤ) * s j

theorem mixed_eq (h x : Word k m) (u : R → Word k m) :
    mixed h x u = inner h (drift x u) := by
  simp only [mixed,inner,dot,drift, Nat.cast_sum, Nat.cast_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
  exact Finset.sum_comm

theorem square (x : Word k m) (u : R → Word k m) :
    mass x u - 2 * mixed x x u =
      ∑ i, ∑ j, (((u i j : ℕ) : ℤ) - (x j : ℤ))^2 := by
  simp only [mass,mixed,dot,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem rigid (x : Word k m) (u : R → Word k m)
    (h : mass x u - 2 * mixed x x u = 0) : ∀ i, u i = x := by
  rw [square,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  intro i
  have e := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
  ext j
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp (e j (Finset.mem_univ j)))

def system (o : P) (h : Word k m) (u : P → Word k m) (g : Q → Word k m) :=
  drift (u o) u + drift h g = 0 ∧ mass (u o) u = 0 ∧
    mass h g + 2 * mixed h (u o) u = 0

theorem solve (o : P) (h : Word k m) (u : P → Word k m) (g : Q → Word k m) :
    system o h u g ↔ (∀ i, u i = u o) ∧ ∀ j, g j = h := by
  constructor
  · rintro ⟨s,mu,mg⟩
    have z : mixed h (u o) u + mixed h h g = 0 := by
      rw [mixed_eq,mixed_eq]
      have e : inner h (drift (u o) u + drift h g) = 0 := by rw [s]; simp [inner]
      simpa only [inner, Pi.add_apply, mul_add, Finset.sum_add_distrib] using e
    have gg := rigid h g (by linarith only [mg,z])
    have du : drift (u o) u = 0 := by
      have dg : drift h g = 0 := by ext; simp [drift,gg]
      simpa only [dg,add_zero] using s
    exact ⟨rigid _ _ (by rw [mu,mixed_eq,du]; simp [inner]),gg⟩
  · rintro ⟨hu,hg⟩
    have du : drift (u o) u = 0 := by ext; simp [drift,hu]
    have dg : drift h g = 0 := by ext; simp [drift,hg]
    refine ⟨by simp [du,dg], ?_, ?_⟩
    · simp [mass,hu]
    · simp [mass,mixed,hu,hg]

theorem drift_bound (m : ℕ) (x : Word k m) (u : R → Word k m) (j : Fin k) :
    |drift x u j| ≤ (Fintype.card R : ℤ) * m := by
  have h : |drift x u j| ≤ ∑ _ : R, (m : ℤ) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro i _
    have a := (u i j).isLt
    have b := (x j).isLt
    rw [abs_le]
    omega
  simpa using h

theorem exactDrift {N : ℕ} (o : P) (h : Word k m) (u : P → Word k m)
    (g : Q → Word k m) (hn : (Fintype.card P + Fintype.card Q)*m < N) :
    (fun i => ((drift (u o) u + drift h g) i : ZMod N)) = 0 ↔
       drift (u o) u + drift h g = 0 := by
  constructor
  · intro hz
    ext i
    have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hz i)
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv
    rw [Int.natAbs_natCast]
    rw [← Int.ofNat_lt,Int.natCast_natAbs]
    refine (abs_add_le _ _).trans_lt ((add_le_add (drift_bound m (u o) u i)
      (drift_bound m h g i)).trans_lt ?_)
    rw [← add_mul]
    exact_mod_cast hn
  · intro hz
    rw [hz]
    ext
    simp
end SquareCopy
end

/- A local message consists of one residue, one squared norm and one
scalar product. All three are computed from letters read at that site. -/
@[expose] public noncomputable section
namespace SquareCopy
open scoped Classical
variable {k m N p e : ℕ} {P Q : Type} [Fintype P] [Fintype Q]
abbrev Tone (k N : ℕ) := Fin k → ZMod N
abbrev Row (k m N : ℕ) := ZMod N × Fin (k*m^2+1) × Fin (k*m^2+1)
abbrev Batch (P Q : Type) (k m N : ℕ) :=
  Row k m N × (P → Row k m N) × (Q → Row k m N)
abbrev Ticket (P Q : Type) (k m N : ℕ) := Tone k N × Batch P Q k m N

def measurement (a : Tone k N) (v : Word k m) : ZMod N :=
  ∑ j, (v j : ℕ) * a j

def row (a : Tone k N) (v x : Word k m) : Row k m N :=
  (measurement a v, ⟨_,dot_lt v v⟩, ⟨_,dot_lt x v⟩)

def actual (a : Tone k N) (h : Word k m) (u : P → Word k m) (g : Q → Word k m) :
    Batch P Q k m N :=
  (row a h h, fun i => row a (u i) h, fun j => row a (g j) (g j))

def energy (o : P) (r : Batch P Q k m N) : Prop :=
  let u := r.2.1
  let g := r.2.2
  (∑ i, (((u i).2.1.val : ℤ) - (u o).2.1.val)) = 0 ∧
    (∑ j, (((g j).2.1.val : ℤ) - r.1.2.1.val)) +
      2 * (∑ i, (((u i).2.2.val : ℤ) - (u o).2.2.val)) = 0

def test (o : P) (r : Batch P Q k m N) : ZMod N :=
  (∑ i, ((r.2.1 i).1 - (r.2.1 o).1)) + (∑ i, ((r.2.2 i).1 - r.1.1))

lemma measured {R : Type} [Fintype R] (a : Tone k N) (x : Word k m)
    (u : R → Word k m) :
    (∑ i, (measurement a (u i) - measurement a x)) =
      ∑ j, (drift x u j : ZMod N) * a j := by
  simp only [measurement,drift,Int.cast_sum,Int.cast_sub,Int.cast_natCast,Finset.sum_mul,
    sub_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_comm

variable [Fact p.Prime]
local notation "M" => p^(e+1)
def value (p e : ℕ) [Fact p.Prime] (o : P) (r : Batch P Q k m (p^(e+1))) : ℤ :=
  if energy o r then sign p e (test o r) else 0

theorem averaged (o : P) (h : Word k m) (u : P → Word k m) (g : Q → Word k m)
    (hn : (Fintype.card P + Fintype.card Q)*m < M) :
    ∑ a : Tone k M, value p e o (actual a h u g) =
      if (∀ i, u i = u o) ∧ (∀ j, g j = h) then ((M:ℕ):ℤ)^k else 0 := by
  let t : Tone k M := fun i => ((drift (u o) u + drift h g) i : ZMod M)
  have act (a : Tone k M) : test o (actual a h u g) = read a t := by
    simp only [test,actual,row,measured,read,t,Pi.add_apply,Int.cast_add,add_mul,
      Finset.sum_add_distrib]
  let scalar := mass (u o) u = 0 ∧ mass h g + 2 * mixed h (u o) u = 0
  have out (a : Tone k M) : value p e o (actual a h u g) =
      if scalar then sign p e (read a t) else 0 := by
    rw [value,act]
    exact if_congr Iff.rfl rfl rfl
  have hz : t = 0 ↔ drift (u o) u + drift h g = 0 := exactDrift o h u g hn
  simp_rw [out]
  rw [← if_congr (solve o h u g) rfl rfl]
  have he : system o h u g ↔ drift (u o) u + drift h g = 0 ∧ scalar := Iff.rfl
  rw [if_congr he rfl rfl]
  by_cases hc : scalar
  · simp only [ite_true, orthogonal, Fintype.card_fin, hz, hc,and_true]
  · simp [hc]
end SquareCopy
end

/- A fixed shared ticket specifies a candidate for every local message.
Each site checks exactly one component. The distinguished old site also
checks the message for h and reads the weight of the whole ticket. -/
@[expose] public noncomputable section
namespace SquareCopy
open scoped Classical
variable (K : Type) [Field K] {k m N p e : ℕ} {P Q : Type} [Fintype P] [Fintype Q]
variable [Fact p.Prime]
local notation "M" => p^(e+1)
def coefficient (p e : ℕ) [Fact p.Prime] (o : P) (h : Word k m)
    (t : Ticket P Q k m (p^(e+1))) : K :=
  if t.2.1 = row t.1 h h then
    (((p^(e+1):ℕ):K)^k)⁻¹ * (value p e o t.2 : K)
  else 0

def old (i : P) (h u : Word k m) (t : Ticket P Q k m N) : K :=
  if t.2.2.1 i = row t.1 u h then 1 else 0

def fresh (j : Q) (g : Word k m) (t : Ticket P Q k m N) : K :=
  if t.2.2.2 j = row t.1 g g then 1 else 0

theorem contract (o : P) (h : Word k m) (u : P → Word k m) (g : Q → Word k m)
    (hn : (Fintype.card P + Fintype.card Q)*m < M) (hp : (p:K) ≠ 0) :
    ∑ t : Ticket P Q k m M,
      coefficient K p e o h t * (∏ i, old K i h (u i) t) * (∏ j, fresh K j (g j) t) =
      if (∀ i, u i = u o) ∧ (∀ j, g j = h) then 1 else 0 := by
  let c := (((M:ℕ):K)^k)
  have hc : c ≠ 0 := by simp [c,pow_ne_zero _ hp]
  rw [Fintype.sum_prod_type]
  have check (a : Tone k M) :
      ∑ b : Batch P Q k m M,
        coefficient K p e o h (a,b) * (∏ i, old K i h (u i) (a,b)) *
        (∏ j, fresh K j (g j) (a,b)) =
      c⁻¹ * (value p e o (actual a h u g) : K) := by
    rw [Finset.sum_eq_single (actual a h u g)]
    · simp [actual,coefficient,old,fresh,c]
    · intro b _ hne
      by_cases h1 : b.1 = row a h h
      · by_cases h2 : ∀ i, b.2.1 i = row a (u i) h
        · have h3 : ¬∀ j, b.2.2 j = row a (g j) (g j) :=
            fun t => hne (Prod.ext h1 (Prod.ext (funext h2) (funext t)))
          obtain ⟨j,hj⟩ := not_forall.mp h3
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (show fresh K j (g j) (a,b) = 0
            from ite_eq_right hj),mul_zero]
        · obtain ⟨i,hi⟩ := not_forall.mp h2
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (show old K i h (u i) (a,b) = 0
            from ite_eq_right hi),mul_zero,zero_mul]
      · simp [coefficient,h1]
    · simp
  simp_rw [check]
  rw [← Finset.mul_sum, ← Int.cast_sum, averaged o h u g hn]
  split
  · rw [Int.cast_pow,Int.cast_natCast]
    exact inv_mul_cancel₀ hc
  · simp
end SquareCopy
end

/- The map implementing the transfer has a pure kernel. It does not
use field extensions, limiting matrix entries, or coefficient extraction. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.GridReveal

lemma extract {S X J : Type} [Nonempty J] (L : Layout S X) (s : S) (P : X → J → Prop)
    (h : ∀ x y j k, P x j → P y k → L.rel s x y → j = k) :
    ∃ r, L.At s r ∧ ∀ x j, P x j → r x = j := by
  have e (i : L.Leg s) : ∃ j, ∀ x k, P x k → L.coord s x = i → j = k := by
    by_cases hx : ∃ x j, P x j ∧ L.coord s x = i
    · obtain ⟨x,j,hx,rfl⟩ := hx
      exact ⟨j, fun y k hy he => h x y _ _ hx hy ((L.coord_eq_iff ..).mp he.symm)⟩
    exact ⟨Classical.ofNonempty, fun x k hx' he => (hx ⟨x,k,hx',he⟩).elim⟩
  choose f hf using e
  exact ⟨_,(L.at_coord s).then_apply f, fun _ _ hp => hf _ _ _ hp rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.GridReveal
open OAI.NumberTheory.ExtendedRiemannHypothesis.GridReveal

namespace SquareCopy
variable {K S P Q A X : Type} [Field K] [Fintype P] [Nonempty P] [Fintype Q]
  [Finite X] [Finite A] [Nonempty A] [DecidableEq A] {k m p e : ℕ} [Fact p.Prime]
local notation "M" => p^(e+1)

end SquareCopy
end

/- One common residue vector of length k. All remaining data have
a fixed number of coordinates, independent of k. -/
@[expose] public noncomputable section
namespace SquareCopy
open scoped Classical

def overhead (r q : ℕ) := (3*r) * (3*r*q*((2*q^2)^2))^r

theorem overhead_pos {r q : ℕ} (hr : 0 < r) (hq : 0 < q) : 0 < overhead r q := by
  unfold overhead
  positivity

theorem radix {K : Type} [Field K] {av : AbsoluteValue K ℝ} (hv : IsNonarchimedean av) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 3 ∧ av (p:K) = 1 := by
  have unit (n : ℕ) : av (n:K) ≤ 1 := hv.apply_natCast_le_one (by simp) (map_one av)
  by_cases h : av ((2:ℕ):K) = 1
  · exact ⟨2,by decide,by decide,h⟩
  · refine ⟨3,by decide,le_rfl,le_antisymm (unit _) ?_⟩
    have s := hv ((3:ℕ):K) (-((2:ℕ):K))
    rw [show (((3:ℕ):K) + -((2:ℕ):K)) = 1 by push_cast; ring,map_one,av.map_neg] at s
    exact (le_max_iff.mp s).resolve_right (fun e => h (le_antisymm (unit 2) e))

theorem power_range {p n : ℕ} (hp : p.Prime) (hs : p ≤ 3) (hn : 0 < n) :
    n < p^(Nat.log p n+1) ∧ p^(Nat.log p n+1) ≤ 3*n := by
  refine ⟨Nat.lt_pow_succ_log_self hp.one_lt _,?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul hs (Nat.pow_log_le_self _ hn.ne')

theorem digit_counts {k q : ℕ} (hq : 0 < q) :
    k*(q^k)^2 + 1 ≤ (2*q^2)^k := by
  have hm : 1 ≤ (q^k)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ (k+1)*(q^k)^2 := by rw [add_mul,one_mul]; omega
    _ ≤ 2^k*(q^k)^2 := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
    _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm k 2,pow_mul]

theorem ticket_card {P Q : Type} [Fintype P] [Fintype Q] (k m N : ℕ) [NeZero N] :
    Nat.card (Ticket P Q k m N) =
       N^k * (N*(k*m^2+1)^2)^(Fintype.card P + Fintype.card Q + 1) := by
  unfold Ticket
  simp only [Tone,Batch,Row,Nat.card_prod,Nat.card_fun,Nat.card_zmod,Nat.card_fin,
    Nat.card_eq_fintype_card (α:=P),Nat.card_eq_fintype_card (α:=Q),
    pow_add,pow_one,sq]
  ring

theorem count {P Q : Type} [Fintype P] [Fintype Q] {k q N : ℕ} [NeZero N]
    (hk : 0 < k) (hq : 0 < q)
    (hN : N ≤ 3*((Fintype.card P + Fintype.card Q + 1)*q^k)) :
    Nat.card (Ticket P Q k (q^k) N) ≤
       q^(k*k) * (overhead (Fintype.card P + Fintype.card Q + 1) q)^k := by
  rw [ticket_card]
  let r := Fintype.card P + Fintype.card Q + 1
  let A := 3*r
  let B := 2*q^2
  have b : N ≤ A*q^k := by rw [← Nat.mul_assoc] at hN; exact hN
  have c : N ≤ (A*q)^k := by
    rw [mul_pow]
    exact b.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow hk.ne' _))
  have d := digit_counts (k:=k) hq
  calc
    _ ≤ (A*q^k)^k * ((A*q)^k * (B^k)^2)^r :=
      Nat.mul_le_mul (Nat.pow_le_pow_left b _) (Nat.pow_le_pow_left
        (Nat.mul_le_mul c (Nat.pow_le_pow_left d _)) _)
    _ = _ := by
      change _ = q^(k*k) * (A * (A*q*(B^2))^r)^k
      rw [mul_pow A (q^k),← pow_mul q,← pow_mul B,Nat.mul_comm k 2,pow_mul B,
        ← mul_pow,← pow_mul _ k r,Nat.mul_comm k r,pow_mul _ r k,
        Nat.mul_comm (A^k),mul_assoc,← mul_pow]
end SquareCopy
end

/- A k²-letter decision needs log C / k extra nats per letter.
   The actual finite family is given by SquareCopy.transfer. -/
