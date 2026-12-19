module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Simulation.HostPacket
import RH.Tactics.Diagonal

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

abbrev State := Plan s × Cargo.Cert s
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (Cargo.certCodec s)

local instance : Finite (State s) := (stateCodec s).finite_dom

abbrev Star := Dir s → State s

abbrev Site := s.Header × Star s
abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)

variable {s}

/-- Site compatibility. -/
def Check (h : s.Header) (z : Star s) : Prop :=
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2)

open Classical in
def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0

theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide

abbrev States (s : Scale) := s.pid → State s

section
variable (x : s.Input) (i : s.Pin)

def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)

def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)

def certify (v : Plans s) : States s :=
  fun p => (v p, Cargo.cert (cargo x i v) p)

theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  change (∀ p, Cargo.Check p (cargo x i v p) (star (Prod.snd ∘ z) p)) ↔ _
  rw [Cargo.check_iff, and_comm]
  exact and_congr_right fun _ => ⟨fun h => funext fun p => Prod.ext rfl (congrFun h p),
    fun h => congrArg (Prod.snd ∘ ·) h⟩

theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi _ _ (fun b hb => not_not.mp (mt (hs b) hb))
    (fun a => (he a).symm)).symm

theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => ite_eq_left (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩

end

/-! ## Complexity of the local check -/

section
variable (s) (w : ℕ)

theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (Cargo.fast_cert s w)).mono (by diag_bound s)

theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    diag_bound s)

theorem length_ok : 2 * (stateCodec s).len ≤ s.n := by
  diag_bound s [(fast_state s 0).len_le]

theorem test_pass :
    Test w (siteCodec s).src (s.B (10^1030)) (fun a => Check a.1 a.2) := by
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  exact (Cargo.test (v := fun (a : Site s) d => (a.2 d).2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.mono (Nat.zero_le _))).mono (by diag_bound s)

theorem digits_sign :
    Digits w (siteCodec s).src (s.B (10^1100)) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by diag_bound s)

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. These words encode the whole star. The shared selector in the
header switches all sites together to the unit contribution.
-/

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false

theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega

def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩

theorem pair_index (a b : State s) (k) :
    pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dite_eq_left (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]

theorem pair_rev_index (a b : State s) (k) :
    pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]

def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))

def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)

theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _

theorem easy_decode (s : Scale) (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..

def blank (s : Scale) : s.Cables := fun _ _ => false

open Classical in
def table (u : s.Invoc) : ℤ :=
  if u.1.2.2.2 then
    if u.1.2.2.1 = 0 ∧ u.2 = blank s then 1 else 0
  else Function.extend encode sign (fun _ => 0) u

def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)

theorem table_abs (u : s.Invoc) : |table u| ≤ 1 := by
  unfold table
  split_ifs
  · decide
  · decide
  by_cases he : ∃ a, encode a = u
  · obtain ⟨a,rfl⟩ := he
    rw [(easy_decode s 0).injective.extend_apply]
    exact sign_abs _
  · rw [Function.extend_apply' _ _ _ he]
    decide

theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  refine ⟨fun _ _ _ _ => table_abs _, ?_⟩
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := h.fst.snd.snd
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (easy_bool_iff.mp hp.snd).test
    (Digits.ite ((hp.fst.eq_const 0).and (h.snd.eq_const (blank s)))
      (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero, len_fin]
      diag_bound s [s.pin_index_len, s.cables_len.le, (s.fast_invocCodec (w := 0)).len_le])

/-! ## Global cable compatibility -/

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩

theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  apply (stateCodec s).inj
  funext k
  have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) p)
    ⟨0, s.L_pos⟩) (index k)
  simp only [wire, pack, pair_index] at h
  exact h

theorem verifier_unit (x : s.Input) (i : Fin (s.D+1)) :
    (verifier s).pinCounts x (i,true) = if i.val = 0 then 1 else 0 := by
  classical
  let c : s.Wiring := ⟨fun _ => blank s, fun _ _ _ => rfl⟩
  rw [pinCounts, finsum_eq_single _ c]
  · by_cases hi : i = 0
    · subst i; simp [verifier, table, c]
    · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [verifier, table, c, hi, hn]
  · intro w hw
    obtain ⟨p,hp⟩ := not_forall.mp (mt (fun h => Subtype.ext (funext h))
      (show w ≠ c from hw))
    have hne : w.val p ≠ blank s := hp
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [verifier, table, hne])

theorem verifier_count (x : s.Input) (i : Fin (s.D+1)) :
    (verifier s).pinCounts x (i,false) = score x (i,false) := by
  rw [pinCounts, ← state_count]
  refine transport wire wire_injective (fun z => Finset.prod_congr rfl fun p _ => ?_) ?_
  · exact (easy_decode s 0).injective.extend_apply sign (fun _ => 0)
      (header x (i,false) p, star z p)
  intro c hc
  have loc (p) : ∃ z, pack z = c.val p := by
    by_contra hp
    apply Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _)
    simp only [verifier, table, Bool.false_eq_true, ite_false]
    apply Function.extend_apply'
    rintro ⟨a, ha⟩
    exact hp ⟨a.2, congrArg Prod.snd ha⟩
  choose y ey using loc
  let z : States s := fun p => y p none
  refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
  change pack (star z p) = _
  rw [← ey]
  apply congrArg pack
  funext r
  cases r with
  | none => rfl
  | some d =>
    apply (stateCodec s).inj
    funext k
    have h := c.property p d (index k).rev
    rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
    exact h.symm

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
