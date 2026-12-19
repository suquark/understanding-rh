module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Expansion
public import RH.Prices.Height.FiniteStock
public import RH.Tensor.Comparison.Duality

/-!
# Nonnegative products of local rows at a single place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical
open Multiplicative

set_option maxHeartbeats 90000

namespace Spool
variable {K T : Type} [Field K] [NumberField K] [Rows K] {a : ℝ}

/-- One finite tree for each member of the input menu. -/
structure Program (x : Obj K T) (a : ℝ) where
  X : Type
  [finite : Fintype X]
  L : Layout T X
  v : X → K
  source : Obj.Res (Raw.of L v).obj x
  d : ℕ
  tree : Basis L v d a

attribute [instance] Program.finite

variable {x y : Obj K T} {c : ℝ}

def Program.mono (r : Program x a) (ha : a ≤ c) : Program x c :=
  ⟨r.X,r.L,r.v,r.source,r.d,r.tree.raise ha⟩

def Program.mul (r : Program x a) (s : Program y c) : Program (x*y) (a+c) :=
  ⟨r.X × s.X,r.L.prod s.L,tmul r.v s.v,r.source.mul s.source,r.d+s.d,r.tree.pair s.tree⟩

def Program.pow (r : Program x a) {m : ℕ} (hm : 0 < m) : Program (x^m) (m*a) := by
  refine ⟨Fin m → r.X,r.L.pow m,tpow r.v m,?_,_,r.tree.copies m hm⟩
  change ((Raw.of r.L r.v).power m).obj.Res (x^m)
  rw [Raw.power_obj]
  exact r.source.pow m

end Spool

variable {K S : Type} [Field K]

variable [NumberField K] [Rows K]
variable {a δ : ℝ}

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {L : Layout S X} {M : Layout S Y} {v : X → K}
set_option maxHeartbeats 150000

variable [Fintype S]

/-- At each place keep its own nonzero outputs. The same signs are used
at every place, but multiplication never combines two different places. -/
def inventory (F : (r : ℕ) → Columns K (Fin r → X)) (n r : ℕ)
    (L : Layout S X) (M : Layout S Y) (t : LocalIndex K) : Set (GradedTensor K S) :=
  {z | ∃ (_ : Nonempty X) (i : (F r).I) (p : SignIndex L M r),
    let d := selectedSign L M r (F r).stack p
    let y := (Raw.of (M.pow r) (act (kernel L M r d) ((F r).row t i))).obj
    y ≠ 0 ∧ z = issue (r*n) y ((F r).grade t i)}

theorem inventory.finite (F : (r : ℕ) → Columns K (Fin r → X)) (n r : ℕ)
    (L : Layout S X) (M : Layout S Y) (t : LocalIndex K) : (inventory F n r L M t).Finite := by
  by_cases hx : Nonempty X
  · let d := selectedSign L M r (F r).stack
    let out (p : (F r).I × SignIndex L M r) :=
      issue (r*n) (Raw.of (M.pow r) (act (kernel L M r (d p.2)) ((F r).row t p.1))).obj
        ((F r).grade t p.1)
    exact (Set.finite_range out).subset fun _ ⟨_,i,j,_,e⟩ => ⟨(i,j),e.symm⟩
  exact Set.finite_empty.subset fun _ ⟨n,_⟩ => (hx n).elim

variable {P : Submonoid (GradedTensor K S)} {x : Obj K S} {b : ℝ}

/-- P must hold for the nonzero outputs of the given rows. The
proof of P may read the source row and the actual restriction. -/
def Spool.Program.accepted (u : Spool.Program x b) (n : ℕ) (P : Submonoid (GradedTensor K S)) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ t (i : (u.tree.rows r).I) y, y ≠ 0 →
    ((u.tree.rows r).obj (u.L.pow r) t i).Res y →
      issue (r*n) y ((u.tree.rows r).grade t i) ∈ P

theorem inventory.legal (u : Spool.Program x b) {n : ℕ} (pos : 0 < n)
    (pay : u.accepted n P) {r : ℕ} (hr : 0 < r) {t z}
    (hz : z ∈ inventory u.tree.rows n r u.L M t) :
    0 < toAdd z.1.1 ∧ z ∈ P := by
  obtain ⟨hx,i,j,nz,rfl⟩ := hz
  let d := selectedSign u.L M r (u.tree.rows r).stack j
  have rel : ((u.tree.rows r).obj (u.L.pow r) t i).Res
      (Raw.of (M.pow r) (act (kernel u.L M r d) ((u.tree.rows r).row t i))).obj :=
    Obj.res_obj.mpr ((Layout.res_iff _ _ _ _).mpr
      ⟨_,(kernel_pure r d).hom (Int.castRingHom K),fun _ => rfl⟩)
  exact ⟨Nat.mul_pos hr pos, pay r hr t i _ nz rel⟩

/-- Every place uses the signs calculated from the archimedean stack.
The target coefficients enter only in forming the linear combination. -/
theorem cash_at [Nonempty X] {n m d c : ℕ} {D : LocalIndex K → Finset (GradedTensor K S)}
    {F : (r : ℕ) → Columns K (Fin r → X)} (z : Y → K)
    (hit : PowerBound.covers L v M z m)
    (g : (F m).Valid (tpow v m) (m*(n*a)) (charge d m))
    (pass : charge (max d (restrictionDegree L M)) m ≤
      ((m*n : ℕ):ℝ)*δ+c)
    (included : ∀ t, inventory F n m L M t ⊆ (D t : Set _)) :
    Cashable a δ ((ofAdd n, (Raw.of M z).obj)^m) D c := by
  have ans := PowerBound.explicit_restriction (V := issues D (m*n)) (F m) hit
    (fun t i d nz => Submonoid.subset_closure (included t ⟨inferInstance,i,d,nz,rfl⟩)) g pass
  simp only [←mul_assoc (m:ℝ), ←Nat.cast_mul] at ans
  have e : (ofAdd n, (Raw.of M z).obj)^m =
      (ofAdd (m*n), (Raw.of (M.pow m) (tpow z m)).obj) :=
    Prod.ext (ofAdd_nsmul m n).symm ((Raw.of M z).power_obj m).symm
  rw [e]
  exact SpanBound.liquid ans

/-- Generating data for a packet. Stating the two required powers separately
keeps all other local expansions out of the execution of this step. -/
def pair (F : (r : ℕ) → Columns K (Fin r → X)) (L : Layout S X) (M : Layout S Y) (n m : ℕ) (t : LocalIndex K) :=
  inventory F n 1 L M t ∪ inventory F n m L M t

section

/-- Smallest repetition count at the actual length n of this letter. -/
def longer (d : ℕ) {n k : ℕ} (_hn : 0 < n) (_hk : 0 < k) := firstPower 1 (d*k) n

theorem longer.spec (d : ℕ) {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    0 < longer d hn hk ∧ (longer d hn hk+1)^(d*k) ≤ 2^(n*longer d hn hk) := by
  simpa only [mul_one] using
    ((firstPower_le (D:=1) (t:=d*k) (n:=longer d hn hk) hn).mp le_rfl)

omit [Fintype S] [NumberField K] [Rows K] in
/-- In degree one every coordinate vector is a restriction of a
nonzero source. Their linear combinations give all targets. -/
theorem PowerBound.covers_one (nz : (Raw.of L v).obj ≠ 0) (M : Layout S Y)
    (z : Y → K) : PowerBound.covers L v M z 1 := by
  let e (i y : Y) := if y = i then (1 : K) else 0
  have basis (i : Y) : PowerBound.covers L v M (e i) 1 := by
    apply PowerBound.covers_of_res
    have h : (Raw.of L v).obj.Res (Raw.of M (e i)).obj :=
      Obj.Res.pure nz (Layout.pure_eq (M:=M) M.local_id (fun _ _ _ _ => M.refl _ _))
    exact Obj.res_obj.mp h
  choose c hc using basis
  refine ⟨fun b => ∑ i, z i * c i b, fun y => ?_⟩
  have first : tpow z 1 y = ∑ i, z i * tpow (e i) 1 y := by
    simp [e]
  rw [first]
  simp_rw [hc,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Only the full block requires a column test. -/
def Spool.Program.fits (u : Spool.Program x b) (M : Layout S Y) (z : Y → K) (m : ℕ) : Prop :=
  (Raw.of M z).obj ≠ 0 → (Raw.of u.L u.v).obj ≠ 0 ∧
    PowerBound.covers u.L u.v M z m

omit [Fintype S] in
theorem Spool.Program.fits_of_res (u : Spool.Program x b) (M : Layout S Y)
    (z : Y → K) (m : ℕ) (rel : x.Res (Raw.of M z).obj) : u.fits M z m := by
  intro nz
  have pred := u.source.trans rel
  exact ⟨pred.ne nz,PowerBound.covers_of_res (Obj.res_obj.mp pred) _⟩

def Spool.Program.degree (u : Spool.Program x b) (M : Layout S Y) :=
  max u.d (restrictionDegree u.L M)

def Spool.Program.stock (u : Spool.Program x b) (M : Layout S Y) (z : Y → K) (n m : ℕ)
    (t : LocalIndex K) :=
  if (Raw.of M z).obj = 0 then ∅ else pair u.tree.rows u.L M n m t

lemma Spool.Program.stock_finite (u : Spool.Program x b) (M : Layout S Y) (z : Y → K) (n m : ℕ)
    (t : LocalIndex K) : (u.stock M z n m t).Finite := by
  unfold stock
  split
  · exact Set.finite_empty
  exact (inventory.finite u.tree.rows n 1 u.L M t).union
    (inventory.finite u.tree.rows n m u.L M t)

lemma Spool.Program.stock_legal (u : Spool.Program x b) (M : Layout S Y) (z : Y → K)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (pay : u.accepted n P) (t : LocalIndex K) :
    u.stock M z n m t ⊆ {w | 0 < toAdd w.1.1 ∧ w ∈ P} := by
  unfold stock
  split
  · exact Set.empty_subset _
  exact Set.union_subset (fun _ => inventory.legal u hn pay Nat.one_pos)
    (fun _ => inventory.legal u hn pay hm)

/-- A successful full-block test pays for one copy with the fixed
allowance and for a full block with no additional cost. -/
theorem cash_layout {n k m : ℕ} {D : LocalIndex K → Finset (GradedTensor K S)}
    (u : Spool.Program x (n*a)) (hk : 0 < k) (hm : 0 < m)
    (pass : (m+1)^(u.degree M*k) ≤ 2^(n*m)) (z : Y → K) (hit : u.fits M z m)
    (included : ∀ t, u.stock M z n m t ⊆ (D t : Set _)) :
    let y := (ofAdd n,(Raw.of M z).obj)
    Cashable a (1/(k:ℝ)) y D (u.degree M) ∧ Cashable a (1/(k:ℝ)) (y^m) D 0 := by
  by_cases hx : (Raw.of M z).obj = 0
  · rw [hx]
    refine ⟨HasSpanBound.zero,?_⟩
    have h0 : (((ofAdd n, (0 : Obj K S))^m).2) = 0 :=
      (map_pow (MonoidHom.snd (Multiplicative ℕ) (Obj K S)) (ofAdd n, 0) m).trans (zero_pow hm.ne')
    unfold Cashable
    rw [h0]
    exact HasSpanBound.zero
  obtain ⟨nz,full⟩ := hit hx
  let ne : Nonempty u.X := ⟨(Raw.exists_ne nz).choose⟩
  have one := PowerBound.covers_one nz M z
  have rows (t) : pair u.tree.rows u.L M n m t ⊆ (D t : Set _) := by
    simpa only [Spool.Program.stock,ite_eq_right hx] using included t
  have g := u.tree.expand
  have small : charge (u.degree M) 1 ≤ ↑(u.degree M) := by
    have h1 : bits (Fin (1+1)) ≤ 1 := by
      rw [bits_le_iff, Real.rpow_one, Fintype.card_fin]
      norm_num
    rw [charge]
    exact mul_le_of_le_one_right (by positivity) h1
  have big : charge (u.degree M) m ≤ ((m*n:ℕ):ℝ)*(1/(k:ℝ))+(0:ℕ) :=
    ((charge_test hk _ _ _).mp pass).trans (by push_cast; exact le_of_eq (by ring))
  have first := cash_at (n:=n) (a:=a) (δ:=1/(k:ℝ)) (c:=u.degree M)
    z one (g 1) (small.trans (le_add_of_nonneg_left (by positivity)))
      (fun t => Set.subset_union_left.trans (rows t))
  rw [pow_one] at first
  exact ⟨first,cash_at (n:=n) (a:=a) (δ:=1/(k:ℝ)) (c:=0)
    z full (g m) big (fun t => Set.subset_union_right.trans (rows t))⟩

end

section
variable {Z : Alpha K S} {k : ℕ}

/-- One program per target gives the same table for all powers and prices.
Only the selected program contributes to the single-copy allowance. -/
theorem stock (hk : 0 < k) (fin : Z.Finite) (pos : ∀ j : Z, 0 < j.val.1)
    (R : Z → Raw K S) (repr : ∀ j, (R j).obj = j.val.2)
    (target : Z → Obj K S) (u : ∀ j, Spool.Program (target j) (j.val.1*a))
    (pay : ∀ j, (u j).accepted j.val.1 P)
    (hits : ∀ j, let := Fintype.ofFinite (R j).X
      (u j).fits (R j).lay (R j).val (longer ((u j).degree (R j).lay) (pos j) hk)) :
    ∃ (D : LocalIndex K → Finset (GradedTensor K S)) (c : ℕ),
      (∀ t, ∀ z ∈ D t, 0 < toAdd z.1.1 ∧ z ∈ P) ∧ finiteBill fin D a (1/(k:ℝ)) c := by
  let := fin.fintype
  let (j : Z) := Fintype.ofFinite (R j).X
  let e (j : Z) := (u j).degree (R j).lay
  let m (j : Z) := longer (e j) (pos j) hk
  have test (j : Z) := longer.spec (e j) (pos j) hk
  let s (j : Z) := (u j).stock (R j).lay (R j).val j.val.1 (m j)
  let D (t : LocalIndex K) := (Set.finite_iUnion (fun j : Z =>
    (u j).stock_finite (R j).lay (R j).val j.val.1 (m j) t)).toFinset
  have eqD (t) : (D t : Set _) = ⋃ j : Z, s j t := Set.Finite.coe_toFinset _
  have sound (t) : (D t : Set (GradedTensor K S)) ⊆ {z | 0 < toAdd z.1.1 ∧ z ∈ P} := by
    rw [eqD]
    exact Set.iUnion_subset fun j => (u j).stock_legal _ _ (pos j) (test j).1 (pay j) t
  refine ⟨D,_,fun t _ hz => sound t hz,m,e,rfl,fun j => ?_⟩
  have eq : (Raw.of (R j).lay (R j).val).obj = j.val.2 := repr j
  have covered (t) : s j t ⊆ (D t : Set _) := by rw [eqD]; exact Set.subset_iUnion (fun i => s i t) j
  have ans := cash_layout (M:=(R j).lay) (u j) hk (test j).1 (test j).2 (R j).val (hits j) covered
  rw [eq] at ans
  exact ⟨(test j).1,ans⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
