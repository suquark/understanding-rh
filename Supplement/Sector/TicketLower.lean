import RH.Digits.Recovery.PaymentEnd
import RH.Bounds.PrimePowers.Readout.SingleRecovery
import RH.Bounds.PrimePowers.Readout.SingleIncome
import RH.Digits.Assembly.WholeAssembly
import RH.Certificates.Unified.BinaryListsKit
import Mathlib.Analysis.Complex.ExponentialBounds

/- A lower certificate at a fixed temperature. The finite arithmetic input
   contains the names of T and the sectors and the exact two logarithmic amounts.
   No prime-mass failure or upper price bound enters the proof. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice ExactPrice.RationalOnly ExactPrice.Issue
open Thermal.Witness UniformDigits.BinomialRead

namespace TicketLower
attribute [local implicit_reducible] Bose.map

/-- Number of copies, ordinary sector, total score across the copies. -/
abbrev Entry := ℕ × RawCode × Amount

/-- The amount B contains the digit budget and the reference cost. -/
def row (n : ℕ) (T : RawCode) (B : Amount) (r : Entry) : Test Reading :=
  .le (.plus (.var (global r.2.1)) (.const r.2.2))
    (.mul (r.1 : ℚ) (.plus (.plus (.var (global T)) (.const B))
      (.mul (16 * n) (.log 2))))

def checkAt (n : ℕ) (T : RawCode) (B : Amount) (pages : ℕ → List Entry) (m : ℕ) : Bool :=
  (Certificate.issue (prefixAt m)).isSome &&
    exclude (Test.all (row n T B) (pages m)) (prefixAt m)

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

lemma row_ok (n : ℕ) (T : RawCode) (B : Amount) (r : Entry) (u : Unified.Row K) :
    holdsAt w (row n T B r) u ↔
    u.H (RationalRead.seen w r.2.1) + r.2.2.val ≤
      (r.1 : ℝ) * (u.H (RationalRead.seen w T) + B.val + 16*n*Real.log 2) := by
  rw [holdsAt, Test.rename_ok, row, Test.le_ok, sub_nonpos]
  simp only [Lin.eval, Lin.eval_log, Function.comp_apply, global, decode, Algebraic.H,
    Algebraic.columns, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat]

lemma list_ok (n : ℕ) (T : RawCode) (B : Amount) (l : List Entry) (u : Unified.Row K) :
    holdsAt w (Test.all (row n T B) l) u ↔ ∀ r ∈ l, holdsAt w (row n T B r) u := by
  simp only [holdsAt, Test.rename_ok, Test.all_ok]

variable [PrimeBase K] {Z : Kit K} {j : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod 2}
  {Ω : Type*} {G : Filter Ω} (D : Paired Z j ρ G)
  {L X I : Type} [Fintype L] [Finite X] [Finite I]
  {A : Graded (ZMod 2) L X I} {U : Graded K L X I}

/-- The actual sequence of bounded scans need only keep each eligible sector
    from some point on. It can repeat entries and reorder the list. -/
theorem eventual
    (seed : Z.Seed) (fund : PanelFunded Z)
    {n : ℕ} (T : RawCode) (base : Amount)
    (large : ∃ S : Finset U.LiveTest,
      (∀ r ∈ S, ∃ a : A.LiveTest, r.val = a.val) ∧
      ∀ᶠ u in G, ∃ r ∈ S, 13*(n:ℝ) <
        U.evaluation r (D.old u).H - ((D.old u).H (RationalRead.seen w T) + base.val))
    (pages : ℕ → List Entry)
    (cover : ∀ r : U.LiveTest, (∃ a : A.LiveTest, r.val = a.val) →
      ∃ s : RawCode, ∃ z : Amount,
        RationalRead.seen w s = seen (U.sectorView r.val.1 r.val.2) (U.sector r.val.1 r.val.2) ∧
        z.val = U.score r.val.2 ∧ ∀ᶠ m in atTop, (r.val.1,s,z) ∈ pages m) :
    ∀ᶠ m in atTop, checkAt n T base pages m = true := by
  classical
  obtain ⟨S,eligible,high⟩ := large
  choose code score hcode hscore found using
    fun r : ↥S => cover r.val (eligible r.val r.property)
  let f := fun r : ↥S => (r.val.val.1, code r, score r)
  let fixed := (Finset.univ : Finset ↥S).toList.map f
  have no : ∀ᶠ u in plus Z, ¬holdsAt w (Test.all (row n T base) fixed) u := by
    rw [← D.recover, eventually_map]
    filter_upwards [high] with u hu ok
    obtain ⟨r,hr,ht⟩ := hu
    let i : ↥S := ⟨r,hr⟩
    have h := (row_ok w n T base (f i) _).mp
      ((list_ok ..).mp ok (f i) (List.mem_map_of_mem (by simp)))
    dsimp only [f] at h
    rw [hcode i, hscore i, mul_comm, ← div_le_iff₀ (Nat.cast_pos.mpr i.val.property.1)] at h
    have bound : 16*(n:ℝ)*Real.log 2 ≤ 13*n := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
    unfold Graded.evaluation at ht
    dsimp only [i] at h
    linarith only [h,ht,bound]
  filter_upwards [detected w _ no, eventually_all.mpr found] with m hm present
  obtain ⟨l,hl⟩ := Certificate.printed w seed fund (prefixAt m)
  rw [checkAt, hl, Bool.and_eq_true, exclude_iff w]
  refine ⟨rfl, fun y hy q => (exclude_iff w _ _).mp hm y hy ((list_ok ..).mpr ?_)⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact (list_ok ..).mp q _ (present i)

section Scan
variable {P R : Type} [DecidableEq P] [DecidableEq R]

/-- Assign the integers from zero to m independently, in the given order. -/
def vectors (m : ℕ) : List P → List (P → ℕ)
  | [] => [fun _ => 0]
  | i::l => (List.range (m+1)).flatMap fun v =>
      (vectors m l).map (fun f => Function.update f i v)

theorem vectors_ok (m : ℕ) (l : List P) (f : P → ℕ) :
    f ∈ vectors m l ↔ (∀ i, f i ≤ m) ∧ ∀ i ∉ l, f i = 0 := by
  induction l generalizing f with
  | nil =>
    simp only [vectors,List.mem_singleton, List.not_mem_nil,not_false_eq_true,forall_true_left]
    exact ⟨by rintro rfl; exact ⟨fun _ => Nat.zero_le _,fun _ => rfl⟩,
           fun h => funext h.2⟩
  | cons i l ih =>
    simp only [vectors,List.mem_flatMap,List.mem_range,Nat.lt_succ_iff,List.mem_map]
    constructor
    · rintro ⟨v,hv,g,hg,rfl⟩
      obtain ⟨hb,hz⟩ := (ih g).mp hg
      constructor
      · intro j
        by_cases eq : j = i
        · subst j; simpa using hv
        · rw [Function.update_of_ne eq]; exact hb j
      · intro j hj
        rw [List.mem_cons,not_or] at hj
        rw [Function.update_of_ne hj.1,hz j hj.2]
    · rintro ⟨hb,hz⟩
      let g := Function.update f i 0
      refine ⟨f i,hb i,g,(ih g).mpr ⟨?_,?_⟩,?_⟩
      · intro j
        by_cases eq : j = i
        · subst j; simp [g]
        · rw [show g j = f j from Function.update_of_ne eq ..]
          exact hb j
      · intro j hj
        by_cases eq : j = i
        · subst j; simp [g]
        · rw [show g j = f j from Function.update_of_ne eq ..]
          exact hz _ (by simp [eq,hj])
      · simp [g]

def scan (powers : List P) (rows : List R)
    (emit : ℕ → (P → ℕ) → (R → ℕ) → Option (RawCode × Amount)) (m : ℕ) : List Entry :=
  (List.range m).flatMap fun k => (vectors m powers).flatMap fun a =>
    (vectors m rows).filterMap fun d => (emit (k+1) a d).map (fun sz => (k+1,sz))

theorem scan_ok (powers : List P) (rows : List R) (hp : ∀ i, i ∈ powers) (hr : ∀ i, i ∈ rows)
    (emit : ℕ → (P → ℕ) → (R → ℕ) → Option (RawCode × Amount))
    (m N : ℕ) (c : RawCode × Amount) :
    (N,c) ∈ scan powers rows emit m ↔ 0 < N ∧ N ≤ m ∧
      ∃ a d, (∀ i, a i ≤ m) ∧ (∀ i, d i ≤ m) ∧ emit N a d = some c := by
  simp only [scan,List.mem_flatMap,List.mem_range,List.mem_filterMap,
    vectors_ok, hp, hr, not_true_eq_false, IsEmpty.forall_iff, forall_true_iff, and_true,
    Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,a,ha,d,hd,c',hc,rfl,rfl⟩
    exact ⟨Nat.succ_pos _,hk,a,d,ha,hd,hc⟩
  · rintro ⟨hn,hm,a,d,ha,hd,hc⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨k,hm,a,ha,d,hd,c,hc,rfl,rfl⟩

theorem printed_eventually [Finite P] [Finite R] (powers : List P) (rows : List R)
    (hp : ∀ i, i ∈ powers) (hr : ∀ i, i ∈ rows)
    {emit : ℕ → (P → ℕ) → (R → ℕ) → Option (RawCode × Amount)}
    {a : P → ℕ} {d : R → ℕ} {N : ℕ} {c : RawCode × Amount}
    (hn : 0 < N) (h : emit N a d = some c) :
    ∀ᶠ m in atTop, (N,c) ∈ scan powers rows emit m := by
  filter_upwards [eventually_ge_atTop N, eventually_all.mpr (fun i => eventually_ge_atTop (a i)),
    eventually_all.mpr (fun i => eventually_ge_atTop (d i))] with m hm ha hd
  exact (scan_ok powers rows hp hr emit m N c).mpr ⟨hn,hm,a,d,ha,hd,h⟩
end Scan

/-- Integer entries are read in lowest terms, so their numerators suffice. -/
def hasOdd (s : RawCode) : Bool :=
  decide (∃ i, ((s.coeff i).num : ZMod 2) ≠ 0)

def keep (sz : RawCode × Amount) : Option (RawCode × Amount) :=
  if hasOdd sz.1 then some sz else none

section Parity
omit [NumberField K] [PrimeBase K]
variable (inc : 𝓞 ℚ →+* K) (red : 𝓞 ℚ →+* ZMod 2)

private lemma read_mod (q : ℚ) (a : 𝓞 ℚ) (h : w q = inc a) :
    (q.num : ZMod 2) = red a := by
  obtain ⟨k,rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
  rw [eq_intCast Rat.ringOfIntegersEquiv.symm k, map_intCast] at h ⊢
  have hq : q = k := w.injective (by rw [map_intCast]; exact h)
  simp [hq]

lemma odd_table {E : Type} [Finite E] (Y : Layout Plane E)
    (z : E → 𝓞 ℚ) {s : RawCode} (hs : RationalRead.seen w s = ticket Y (inc ∘ z)) :
    hasOdd s = true ↔ red ∘ z ≠ 0 := by
  rw [hasOdd,decide_eq_true_eq,Function.ne_iff]
  rw [RationalRead.seen, Watch.place, RawCode.obj, ← Raw.map_obj] at hs
  rcases Raw.obj_eq.mp hs with ⟨e,_,h⟩ | ⟨h,g⟩
  · have lift (i : Fin s.n) := read_mod w inc red (s.coeff i) (z (e i)) (h i)
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e i,fun h => hi ((lift i).trans h)⟩
    · rintro ⟨a,ha⟩
      obtain ⟨i,rfl⟩ := e.surjective a
      exact ⟨i,fun h => ha ((lift i).symm.trans h)⟩
  · constructor
    · rintro ⟨i,hi⟩
      have eq : w (s.coeff i) = 0 := congrFun h i
      have zero : s.coeff i = 0 := w.injective (by rw [map_zero]; exact eq)
      exact (hi (by simp [zero])).elim
    · rintro ⟨i,hi⟩
      have z₀ := read_mod w inc red 0 (z i) (by rw [map_zero]; exact (congrFun g i).symm)
      exact (hi (by simpa using z₀.symm)).elim

/-- Test the very same sector over the integers and modulo two.
The copy count and both total degree vectors are unchanged. -/
lemma odd_sector (T : Bose (𝓞 ℚ) L X) (k : ℝ) (N : ℕ) (d : Graded.Deg X T.I)
    {s : RawCode} (hs : RationalRead.seen w s =
      seen (((T.map inc).graded k).sectorView N d) (((T.map inc).graded k).sector N d)) :
    hasOdd s = true ↔ ((T.map red).graded k).sector N d ≠ 0 := by
  rw [seen,expand_bose] at hs
  rw [ne_eq,← (((T.map red).graded k).sectorView_separates N d).expand_eq_zero,expand_bose]
  exact odd_table w inc red ((T.graded k).sectorView N d).layout _ hs
end Parity

section Actual
open UniformDigits UniformDigits.Whole UniformDigits.Whole.End UniformDigits.Whole.End.Single
open UniformDigits.BinaryCompute Primes Unified.Observation Disk.Binary
open PriceDescent.Window Panel

/-- The fixed-temperature form of the binary reading. The sum of all
cutoffs is computed before the scan depth is chosen. -/
theorem recovery_at (v : Params) (n : ℕ) {outer core : Band}
    (reg : RegularL v.b v.m v.q outer core) (J : Ice G (ZMod 2))
    (red : 𝓞 ℚ →+* ZMod 2) (H : ℕ) {k : ℝ} (hk : 0 < k) :
    let A := plan v n reg
    let width := m v.J v.t + extra
    (∑ p, ((A p).e:ℝ) * (A p).limit) + (n:ℝ)*width ≤ k →
    let U := ((table v n).maskBose (Rows.mask A n width H)
      (letters (𝓞 ℚ) (Rows.signal A n width (x v n) (y v n) ∘ Sigma.fst)
        (Rows.number A n width ∘ Sigma.fst))).map red
    showRows G (fun (_:Unit) => J.center (full v n)) +
      value G (∑ i, (Rows.mask A n width H i).dummy k) ≤
      J.toFamily.graded (U.graded k) + value G ((∑ i, (A i).gap k) + 1) := by
  intro A width large
  have full' : table v n ⊔ Rows.bits A n width (x v n) (y v n) = full v n := by
    have e := Rows.full_eq v n A (fun _ => rfl) (fun _ => rfl)
    rw [Rows.targets A n _ _ _ (y_range v n)] at e
    rw [Rows.targets A n width _ _ (output_range v n)]
    exact e
  have read := Rows.read_price A n width H J red (table v n) (x v n) (y v n) hk large
  dsimp only at read
  rw [full'] at read
  exact read

include D
set_option maxHeartbeats 1800000 in
/-- Every positive temperature at least the sum of the cutoffs works.
Only the rational names, exact prices and one-sector printer are needed. -/
theorem actual (seed : Z.Seed) (fund : PanelFunded Z)
    (v : Params) (hp : 2^128 ≤ v.P)
    {outer core : Band} (reg : RegularL v.b v.m v.q outer core)
    (H : ℕ) (k : ℝ) (hk : 0 < k) (T : RawCode) (basePrice : Amount) :
    let n := OnePeriod.block v
    let A := plan v n reg
    let width := m v.J v.t + extra
    let M := Rows.mask A n width H
    let z := letters (𝓞 ℚ) (Rows.signal A n width (x v n) (y v n) ∘ Sigma.fst)
      (Rows.number A n width ∘ Sigma.fst)
    let U := (table v n).maskBose M z
    let B := (U.map j).graded k
    let X := Empty ⊕ (Σ a, (M a).Y)
    (∑ p, ((A p).e:ℝ) * (A p).limit) + (n:ℝ)*width ≤ k →
    RationalRead.seen w T = (centerRaw K (table v n)).obj →
    basePrice.val = (∑ p, (A p).price) - (∑ p, (A p).gap k) + ∑ a, (M a).dummy k →
    ∀ [DecidableEq U.I] [DecidableEq X] (powers : List U.I) (rows : List X)
      (encode : ℕ → (U.I → ℕ) → (X → ℕ) → RawCode × Amount),
    (∀ i, i ∈ powers) → (∀ i, i ∈ rows) →
    (∀ N : ℕ, 0 < N → ∀ d : Graded.Deg X U.I,
      let out := encode N d.2 d.1
      RationalRead.seen w out.1 = seen (B.sectorView N d) (B.sector N d) ∧
      out.2.val = B.score d) →
    ∀ᶠ m in atTop, checkAt n T basePrice
      (scan powers rows (fun N a d => keep (encode N a d))) m = true := by
  intro n A width M z U B X large name amount_ok _ _ powers rows encode pe re valid
  let F := (U.map ρ).graded k
  have lo := UniformDigits.Whole.from_bits v D hp
  dsimp only at lo
  rw [← Single.charge v n reg] at lo
  have read := recovery_at v n reg D.sheet ρ H hk large
  obtain ⟨S,eligible,high⟩ := high_list D (table v n) (full v n) M z (OnePeriod.block_pos v) lo read
  refine eventual w D (A:=F) (U:=B) seed fund T basePrice ⟨S,eligible,?_⟩ _ ?_
  · filter_upwards [high] with p win
    obtain ⟨r,hr,_,_,_,strict⟩ := win
    refine ⟨r,hr,?_⟩
    rw [name,amount_ok]
    unfold rate at strict
    rw [← add_assoc,← sub_sub,sub_right_comm]
    exact strict
  · rintro r ⟨a,eq⟩
    let out := encode r.val.1 r.val.2.2 r.val.2.1
    obtain ⟨hs,hu⟩ := valid r.val.1 r.property.1 r.val.2
    have parity := odd_sector w j ρ U k r.val.1 r.val.2 (s:=out.1)
    have nz : F.sector r.val.1 r.val.2 ≠ 0 := by rw [eq]; exact a.property.2
    refine ⟨out.1,out.2,hs,hu,printed_eventually powers rows pe re (a:=r.val.2.2)
      (d:=r.val.2.1) r.property.1 ?_⟩
    exact ite_eq_left ((parity hs).mpr nz)
end Actual

section Return
variable {n : ℕ} {T : RawCode} {base : Amount} {pages : ℕ → List Entry} {m : ℕ}

/-- A finite rejection concerns every feasible real assignment to the named
    columns, including the nonnegative extensions to new geometric columns. -/
theorem every_solution (stop : checkAt n T base pages m = true)
    (x : Certificate.Column → ℝ)
    (fit : (sheet (requests (prefixAt m)) (prefixAt m).arithmetic).holds 0 (x ∘ Certificate.name))
    (pos : ∀ a, 0 ≤ x (Certificate.name (global a))) :
    ∃ r ∈ pages m, (r.1 : ℝ) * (x (Certificate.name (global T)) + base.val + 10*n) <
      x (Certificate.name (global r.2.1)) + r.2.2.val := by
  rw [checkAt, Bool.and_eq_true] at stop
  have no := stop.2
  rw [exclude, Test.reject_iff] at no
  by_contra! low
  apply no x
  rw [Test.rename_ok]
  refine Test.allow globalBit ⟨fit,(Test.all_ok ..).mpr ?_⟩ le_rfl ?_
  · intro r hr
    rw [row, Test.le_ok, sub_nonpos]
    simp only [Lin.eval,Lin.eval_log,Function.comp_apply,Rat.cast_natCast,Rat.cast_mul,
      Rat.cast_ofNat,Nat.cast_ofNat]
    apply (low r hr).trans
    have bound : 10*(n:ℝ) ≤ 16*n*Real.log 2 := by
      rw [mul_right_comm 16]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg n)
    exact mul_le_mul_of_nonneg_left (add_le_add_right bound _) (Nat.cast_nonneg _)
  · rintro (a|a) h
    · exact pos a
    · cases h

def first (q : ℕ → Bool) (ok : ∀ᶠ k in atTop, q k = true) : ℕ :=
  Nat.find (((eventually_gt_atTop 0).and ok).exists)

theorem certificate (ok : ∀ᶠ k in atTop, checkAt n T base pages k = true) :
    let u := first (checkAt n T base pages) ok
    0 < u ∧ (∀ k < u, 0 < k → checkAt n T base pages k ≠ true) ∧
      (∃ l, Certificate.issue (prefixAt u) = some l ∧ Certificate.check (prefixAt u) l = true) ∧
      exclude (Test.all (row n T base) (pages u)) (prefixAt u) = true := by
  let h := ((eventually_gt_atTop 0).and ok).exists
  obtain ⟨large,pass⟩ := Nat.find_spec h
  rw [checkAt, Bool.and_eq_true] at pass
  obtain ⟨live,rejected⟩ := pass
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp live
  exact ⟨large,fun k hk h₀ good => Nat.find_min h hk ⟨h₀,good⟩,⟨l,hl,Certificate.verified hl⟩,rejected⟩
end Return
section Steps
variable {X' : Type} [DecidableEq X']

/-- Each step records the variable to remove and the input rows. The final
    row system has no variable. A separate list is printed for each branch. -/
abbrev Steps (Y : Type) := List (Option Y × List (Cut Y))

def steps : List X' → List (Cut X') → Steps X'
  | [], a => [(none,a)]
  | i::l, a => (some i,a) :: steps l (project i a)

def replay : Steps X' → Option (Answer X')
  | [] => none
  | (none,a)::_ => solve [] a
  | (some i,a)::l => (replay l).map (back i a)

theorem steps_ok (l : List X') (a : List (Cut X')) : replay (steps l a) = solve l a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [steps,replay,ih,solve]

def projected (t : Test X') : List (Steps X') :=
  t.casesOf.map fun a => steps (Test.keys a) (a.map Cut.mono)

def readSteps : List (Steps X') → Option (X' → Amount)
  | [] => none
  | s::l => match replay s with
    | some u => some u.get
    | none => readSteps l

/-- Replay agrees with the solver on the recomputed trace. This statement
    is for the canonical trace, with no trust in a separately supplied one. -/
theorem replay_ok (t : Test X') : readSteps (projected t) = t.run := by
  unfold projected Test.run
  induction t.casesOf with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,readSteps,steps_ok,Test.search,ih]
    cases solve (Test.keys a) (a.map Cut.mono) <;> rfl

def augmented (q : GroundInput) (t : Test Reading) :=
  (((sheet (requests q) q.arithmetic).both t).protect globalBit).rename Certificate.name

def report (n : ℕ) (T : RawCode) (B : Amount) (pages : ℕ → List Entry)
    (ok : ∀ᶠ k in atTop, checkAt n T B pages k = true) :=
  let m := first (checkAt n T B pages) ok
  let p := prefixAt m
  let l := pages m
  let q := Test.all (row n T B) l
  (m,l,(Certificate.issue p).getD [],projected (Certificate.system p),projected (augmented p q))

theorem report_ok {n : ℕ} {T : RawCode} {B : Amount} {pages : ℕ → List Entry}
    (ok : ∀ᶠ k in atTop, checkAt n T B pages k = true) :
    let out := report n T B pages ok
    let p := prefixAt out.1
    let sol := out.2.2.1
    0 < out.1 ∧ (∀ k < out.1, 0 < k → checkAt n T B pages k ≠ true) ∧
    out.2.1 = pages out.1 ∧ Certificate.check p sol = true ∧
    (readSteps out.2.2.2.1).map (fun u => (Certificate.keys p).map u) = some sol ∧
    readSteps out.2.2.2.2 = none := by
  obtain ⟨pos,min,⟨l,h,pass⟩,no⟩ := certificate ok
  refine ⟨pos,min,rfl,?_,?_,?_⟩
  · simpa only [report,h,Option.getD_some] using pass
  · dsimp only [report]
    rw [replay_ok,h,Option.getD_some]
    exact h
  · dsimp only [report]
    rw [replay_ok, ← Option.isNone_iff_eq_none]
    exact no
end Steps

end TicketLower
