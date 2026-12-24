import RH.Tensor.Regroup.Failure
import RH.Tensor.Grammar.DSLArithmetic
import Mathlib.Tactic.NormNum
import Lean.Util.FoldConsts
import RH.Tensor.Grammar.DSLLogic
import RH.Tensor.Simulation.RingCount
import RH.Tactics.Diagonal

/-! A binary Boolean circuit for a computation by gates of at most four inputs.
One gate with n inputs costs at most 3 * (2^n - 1) binary gates. -/

section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost

variable {σ : Type}

/-- A step reads two available signals, forms one Boolean output, and
adds it to the signals available for later steps. Constants are free. -/
inductive Binary : Signals σ → ℕ → Signals σ → Prop
  | stop {S : Signals σ} {k} {D} (h : D ⊆ available S) : Binary S k D
  | gate {S : Signals σ} {k} {D} (a b : σ → Bool) (f : Bool → Bool → Bool)
      (ha : a ∈ available S) (hb : b ∈ available S)
      (h : Binary (insert (fun x => f (a x) (b x)) S) k D) : Binary S (k+1) D

namespace Binary
variable {S T D : Signals σ} {k l : ℕ}

theorem weaken (h : Binary S k D) (hs : S ⊆ available T) (hk : k ≤ l) :
    Binary T l D := by
  induction h generalizing T l with
  | stop h => exact .stop (h.trans (available_sup hs))
  | gate a b f ha hb _ ih =>
    obtain _|l := l
    · omega
    apply gate a b f (available_sup hs ha) (available_sup hs hb)
    exact ih (by rw [available_insert]; exact Set.insert_subset_insert hs)
      (Nat.le_of_succ_le_succ hk)

theorem mono (h : Binary S k D) (hk : k ≤ l) : Binary S l D :=
  h.weaken Set.subset_union_left hk

/-- Prepend a truth table to an existing circuit, splitting the first bit.
The final three gates compute the two selected terms and their disjunction. -/
theorem prepend {n : ℕ} (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ available S)
    (f : (Fin n → Bool) → Bool)
    (h : Binary (insert (fun x => f (a · x)) S) k D) :
    Binary S (k + 3 * (2^n - 1)) D := by
  induction n generalizing S k with
  | zero =>
    apply h.weaken _ (by simp)
    refine Set.insert_subset ?_ Set.subset_union_left
    exact .inr ⟨f (fun _ => false), funext fun x => congrArg f (Subsingleton.elim ..)⟩
  | succ n ih =>
    let t (i : Fin n) := a i.succ
    let g (b : Bool) (u : Fin n → Bool) := f (Fin.cons b u)
    let r (b : Bool) (x : σ) := g b (t · x)
    let left (x : σ) := !a 0 x && r false x
    let right (x : σ) := a 0 x && r true x
    have eq : (fun x => left x || right x) = (fun x => f (a · x)) := by
      funext x
      let u : Fin (n+1) → Bool := fun i => a i x
      change (!u 0 && f (Fin.cons false (Fin.tail u)) ||
        u 0 && f (Fin.cons true (Fin.tail u))) = f u
      conv => rhs; rw [← Fin.cons_self_tail u]
      cases u 0 <;> simp
    have tail : Binary (insert (r true) (insert (r false) S)) (k+3) D := by
      apply gate (a 0) (r false) (fun b z => !b && z)
      · simp [available_insert,ha]
      · simp [available_insert]
      apply gate (a 0) (r true) (fun b z => b && z)
      · simp [available_insert,ha]
      · simp [available_insert]
      apply gate left right (fun b z => b || z)
      · simp [available_insert,left]
      · simp [available_insert,right]
      rw [eq]
      apply h.weaken _ le_rfl
      rw [available_insert]
      apply Set.insert_subset_insert
      intro u hu
      simp [available_insert, (show u ∈ available S from .inl hu)]
    have b := ih (S := insert (r false) S) t
      (fun i => by rw [available_insert]; exact .inr (ha i.succ)) (g true) tail
    apply (ih (S := S) t (fun i => ha i.succ) (g false) b).mono
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

theorem from_four (h : Makes 0 S k D) : Binary S (45*k) D := by
  induction h with
  | stop h => exact .stop h
  | @step S k D n hn a ha f _ ih =>
    apply (prepend a ha f ih).mono
    have bd : 2^n ≤ 16 := Nat.pow_le_pow_right (by decide) (show n ≤ 4 from hn)
    omega

end Binary
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
end

/-! The two low bits encode -1, 0 and 1 without a decoder in the circuit.
Count two incoming wires per binary gate, two output wires, two constant
sources and every input position. -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
set_option exponentiation.threshold 6000

def answer (z : ℤ) (i : Fin 2) := z.testBit i.val

theorem answer_recovers (z : ℤ) (h : |z| ≤ 1) :
    (if answer z 1 then -1 else if answer z 0 then 1 else 0 : ℤ) = z := by
  have := abs_le.mp h
  rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl|rfl|rfl <;> decide

def binaryGates (s : Scale) := 45 * (2 * s.n^6)

theorem gates_and_wires (s : Scale) :
    3 * binaryGates s + (invocCodec s).len + 4 ≤ s.n^100 := by
  unfold binaryGates Scale.n
  rw [← s.B_mul, ← s.B_mul]
  diag_bound s [(fast_invocCodec s (w := 0)).len_le]

theorem binary_verifier (s : Scale) :
    Binary (invocCodec s).src (binaryGates s)
      (Set.range (fun i (u : Invoc s) => answer ((verifier s).run u) i)) := by
  have h := verifier_digits s 0
  have e : s.B (6*peak) = s.n^6 := by rw [Nat.mul_comm, s.B_mul]
  rw [e] at h
  have m := Makes.range (I := Fin 2) (fun i => h i.val)
  rw [Nat.card_fin] at m
  exact Binary.from_four m

theorem small_circuit (s : Scale) : ∃ F : Table s, F.Fast ∧
    (∀ x, F.val x = 1 + publicValue x) ∧
    (∀ u : Invoc s, (if answer (F.run u) 1 then -1 else
       if answer (F.run u) 0 then 1 else 0 : ℤ) = F.run u) ∧
    ∃ k : ℕ, 3*k + (invocCodec s).len + 4 ≤ s.n^100 ∧
      Binary (invocCodec s).src k (Set.range (fun i (u : Invoc s) => answer (F.run u) i)) := by
  refine ⟨verifier s, verifier_fast s, all_inputs, ?_, binaryGates s,
    gates_and_wires s, binary_verifier s⟩
  rintro ⟨⟨v,b,i⟩,c⟩
  exact answer_recovers _ ((verifier_fast s).bound v b i c)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
end
end

/-! Exact header size on the scale used by the station decoder. -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
open Codec
variable (s : Scale)

theorem index_length : Nat.clog 2 (s.D+1) = 2*s.L+1 := by
  refine Nat.le_antisymm s.pin_index_len (Nat.succ_le_of_lt ?_)
  by_contra! h
  have he := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
  rw [Scale.D,Scale.N, ← pow_mul,Nat.mul_comm s.L] at he
  exact Nat.not_succ_le_self _ he

theorem slot_length : Nat.clog 2 s.L = Nat.log 2 s.L := by
  rw [Scale.L, s.B_eq, Nat.log_pow (by decide : 1 < 2)]
  apply Nat.le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le_rfl
  · by_contra! h
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl)

theorem exact_header : (headerCodec s).len = 3*s.L + Nat.log 2 s.L + 3 := by
  simp only [headerCodec, siteCodec, len_prod, len_fin, len_bool, s.pid_len,
    index_length s, slot_length s]
  omega

theorem exact_invocation :
    (invocCodec s).len = 3*s.L + Nat.log 2 s.L + 3 + 3*s.n := by
  rw [invocCodec,len_prod, exact_header s, cables_len s]

#print axioms exact_header
#print axioms exact_invocation

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
end
end

/-! Every binary circuit within the paper's size bound belongs to the
class accepted by the simulation. For this direction it suffices to
bound only the number of gates. Unary gates may ignore a constant input. -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost

theorem Binary.makes {σ : Type} {S D : Signals σ} {k : ℕ} (h : Binary S k D) :
    Makes 0 S k D := by
  induction h with
  | stop hs => exact .stop hs
  | @gate S k D a b f ha hb _ ih =>
    let A (i : Fin 2) := if i = 0 then a else b
    have hA (i) : A i ∈ available S := by unfold A; split <;> assumption
    exact .step (by decide) A hA (fun x => f (x 0) (x 1)) ih

variable {s : Scale}

structure ShortFast (F : Table s) : Prop where
  bound (v b i c) : |F v b i c| ≤ 1
  program : ∃ k, k ≤ s.n^100 ∧ Binary (invocCodec s).src k (lowBits 2 F.run)

theorem ShortFast.digits {F : Table s} (h : ShortFast F) :
    Digits 0 (invocCodec s).src (s.B (100*peak)) F.run := by
  obtain ⟨k,hk,prog⟩ := h.program
  rw [Nat.mul_comm 100, s.B_mul]
  apply Digits.of_low (n := 0) (prog.makes.mono hk)
  rintro ⟨⟨v,b,i⟩,c⟩
  change (F v b i c).natAbs ≤ 1
  have := abs_le.mp (h.bound v b i c)
  omega

theorem short_verifier (s : Scale) : ShortFast (verifier s) := by
  refine ⟨(verifier_fast s).bound, binaryGates s, ?_, binary_verifier s⟩
  have := gates_and_wires s
  omega

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
end
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost.Front
open Classical
variable {s : Scale}
set_option exponentiation.threshold 6000

theorem program_slab {F : Table s} (h : ShortFast F) :
    ∃ a : Slab (arity s), a.Small (s.B cutSize) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := ((fast_invocCodec s).mono (by diag_bound s)).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a,hs.mono (by diag_bound s [arity_bound s]) (by diag_bound s),fun u => ?_⟩
  rw [hv,finsum_eq_sum_of_fintype]
  exact ask_sum F u

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost.Front
end
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params Switch
open scoped Classical
set_option exponentiation.threshold 5000
variable {s : Scale} {m q : ℕ}

theorem wide_listing {F : RingHost.Table s} (hf : RingHost.ShortFast F)
    (hm : cutSize ≤ m) (hq : 0 < q) (lt : q < s.T)
    (front : (window m).threshold m first 100 (sepExp m) ≤ s.T)
    (tail : (window m).threshold m last 10000 (sepExp m) ≤ s.T)
    (lo : terminals (first+1) s ≤ capacity m last s q)
    (hi : capacity m last s q ≤ terminals (first+2) s)
    (a : ∀ i<q, early s m i) (b : ∀ i<s.T-q, late s m q i) :
    ∃ A : Soup s, A.Listed ∧ ∀ x, Near (err (2*terminals last s)) (F.val x) (A.val x) := by
  let p := window m
  have sz := p.sizes m first 100 s (sepExp m) rfl front
  obtain ⟨S,small,works⟩ := RingHost.Front.program_slab hf
  obtain ⟨U,well,gate,bundle⟩ := initial S (RingHost.Front.arity_pos s)
    (small.mono (s.B_mono hm) le_rfl) hq sz a
  have cards := RingHost.Front.cards s
  have narrow := well.card.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (tight_width front lt.le))
  have charge : ∀ r d, |U.charge r d| ≤ (2:ℤ)^s.B 200 := by
    intro r d
    apply (well.charge r d).trans
    exact_mod_cast (p.cap_mono 100 s lt.le).trans (sz.final_cap.trans
      (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))))
  have cap : ∀ x (u : (bus m s q U).Deal x), (bus m s q U).Accepted u →
      ∑ i, (u.2 i).rows.card ≤ capacity m last s q := by
    intro x u ha
    have h := (bundle (RingHost.query s x u.1) _ (RingHost.shift_nonpos s u.1.1)
      (RingHost.Front.total s) cards).2
    exact (size_le_volume p.qpos u.2).trans (h u.2 ha).1
  let c := Switch.code (B:=bus m s q U) narrow
  let J := joinOfRegroup U lt.le c charge cap (Switch.regroup U c cap hi)
  have left (x : s.Input) : Near (err (2*terminals last s + 1)) (F.val x) (woven m s q U x) := by
    rw [RingHost.Front.expand works,woven]
    refine Near.sum_budget (n:=2 * ceiling m last s q)
      (k:=RingHost.arity s * (s.N*s.L)) ?_
      (Finset.card_univ.le.trans (RingHost.Front.count x)) ?_
    · exact fun u _ => (bundle (RingHost.query s x u) _ (RingHost.shift_nonpos s u.1)
        (RingHost.Front.total s) cards).1
    · have first_cap := (terminal_mono s (Nat.le_succ first)).trans lo
      have last_cap := (terminal_mono s (by decide : last ≤ first)).trans first_cap
      have hc := (RingHost.Front.cost s).trans first_cap
      have pos : 0 < terminals last s := Nat.mul_pos s.N_pos (s.B_pos _)
      rw [ceiling]
      omega
  obtain ⟨V,g,one,ok,records,weight,check⟩ :=
    back (p.sizes m last 10000 s (sepExp m) rfl tail) ((by decide : 10^950 ≤ cutSize).trans hm)
      lt gate b J.A J.tag J.marked J.labels J.size J.cold J.records J.weight
  have all (x) (e) := check (J.j e) (J.P x e) (J.count e) (J.displays x e) (J.cap x e)
  obtain ⟨A,list,readout⟩ := J.compile V g one ok records weight (fun e => (all (fun _ => false) e).2)
  refine ⟨A,list,fun x => ?_⟩
  have pos : 0 < terminals last s := Nat.mul_pos s.N_pos (s.B_pos _)
  have right : Near (err (2*terminals last s + 1)) (woven m s q U x) (A.val x) := by
    rw [J.regroup,readout]
    exact Near.sum_budget (n:=2*(2*terminals last s)) (k:=terminals last s)
      (fun e _ => (all x e).1) (Finset.card_univ.le.trans J.exterior) (by omega)
  exact (left x).trans_budget right (by omega) (by omega)

/-- The signed count is the same explicit function for all programs.
The addresses depend on the program, but work for all inputs. -/
theorem small_program (step start : ℕ) (hp : 0 < step) (hm : cutSize ≤ m) :
    let s := trialScale m step start
    ∃ q, 0 < q ∧ q < s.T ∧ (tests m step start q s →
      ∀ F : RingHost.Table s, RingHost.ShortFast F →
        ∃ u, ∀ x, Near (1/4) (F.val x) (RingHost.reading u x)) := by
  intro s
  obtain ⟨q,hq,lt,lo,hi,h⟩ := both m step start hp (levels.2.2.1.trans hm)
  refine ⟨q,hq,lt,?_⟩
  intro pass F hf
  obtain ⟨early,late⟩ := h pass
  let p := window m
  let e := sepExp m
  have sizes : max (p.threshold m first 100 e) (p.threshold m last 10000 e) ≤ s.T :=
    (le_max_right _ _).trans (le_max_left (baseRounds m) _)
  obtain ⟨left,right⟩ := max_le_iff.mp sizes
  obtain ⟨A,ha,g⟩ := wide_listing hf hm hq lt left right lo hi early late
  obtain ⟨u,hx⟩ := RingHost.public_input A ha
  have pos : 0 < terminals last s := Nat.mul_pos s.N_pos (s.B_pos _)
  refine ⟨u, fun x => ?_⟩
  rw [hx,show (1/4:ℝ) = err 2 by norm_num [err]]
  exact (g x).relax (by omega)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end

open OAI.NumberTheory.Transcendence.Tensor.Diagonal OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
#print axioms RingHost.exact_header
#print axioms RingHost.exact_invocation
#print axioms RingHost.ShortFast.digits
#print axioms RingHost.short_verifier
#print axioms RingHost.small_circuit
#print axioms small_program

open Lean in
set_option maxHeartbeats 3000000 in
run_cmd do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut todo := #[``small_program]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    if let some i := env.getModuleIdxFor? n then
      let source := env.header.moduleNames[i.toNat]!
      unless source.toString.startsWith "RH." || source == env.mainModule do continue
    let some info := env.find? n | throwError "missing {n}"
    if info.isPartial || info.isUnsafe then throwError "unsafe dependency {n}"
    for d in info.getUsedConstantsAsSet.toList do
      unless visited.contains d do todo := todo.push d
  for n in [``RingHost.public_input,``RingHost.ShortFast.digits,``initial,``back,``both,
      ``RingHost.Front.count,``Switch.regroup,``Switch.compilePublic,``Switch.Source.rigid] do
    unless visited.contains n do throwError "missing dependency {n}"
  for n in [``impossible_at_switch,``failures,``RingHost.verifier,``RingHost.assemble_gates,
      ``RingHost.all_inputs,``RingHost.short_verifier] do
    if visited.contains n then throwError "unwanted dependency {n}"
  logInfo "The uniform bound uses the actual compiler and is independent of the diagonal contradiction."
