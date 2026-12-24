module
public import RH.Tensor.Regroup.Round
public import RH.Tensor.Simulation.RingBus
public import RH.Tensor.Simulation.RingFront
import Mathlib.Tactic.NormNum
public import RH.Tensor.Simulation.HostSimulate
public import RH.Tensor.Comparison.Square

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params
set_option exponentiation.threshold 5000
set_option maxRecDepth 2200

abbrev first := peak + 10^10
abbrev last := peak - gap / 2
abbrev posts := peak - gap

theorem levels :
    posts + 2 ≤ last ∧ last ≤ first ∧ 2*(first+1) ≤ cutSize ∧ 0 < cutSize := by
  unfold posts last first peak gap cutSize
  decide

variable {s : Scale} {m z a : ℕ}

theorem terminal_mono (s : Scale) {z z' : ℕ} (h : z ≤ z') :
    terminals z s ≤ terminals z' s :=
  Nat.mul_le_mul_left _ (s.B_mono h)

theorem terminal_step (z) (s : Scale) :
    terminals (z+1) s = s.B 1 * terminals z s := by
  rw [terminals,terminals,s.B_add]
  ac_rfl

theorem choose_between (s : Scale) (m u v : ℕ) (lo : v ≤ u) (hi : 2*(u+1) ≤ m) (hm : m ≤ s.T) :
    ∃ q, 0 < q ∧ q < s.T ∧
      terminals (u+1) s ≤ capacity m v s q ∧
      capacity m v s q ≤ terminals (u+2) s := by
  have all : terminals (u+1) s ≤ capacity m v s 1 := by
    have H : (u+1) * s.T ≤ m*(s.T-1) := by
      have hx : 2 ≤ s.T := by omega
      calc
        _ ≤ (u+1) * (2*(s.T-1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*(u+1)*(s.T-1) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ hi
    rw [terminals,capacity,terminals,mul_left_comm,← pow_mul,s.B_eq (u+1)]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) H).trans
        (Nat.le_mul_of_pos_right _ (s.B_pos v)))
  let allowed := (Finset.range (s.T+1)).filter
    (fun r => terminals (u+1) s ≤ capacity m v s r)
  have one : 1 ∈ allowed := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),all⟩
  let q := allowed.max' ⟨1,one⟩
  obtain ⟨le,lb⟩ := Finset.mem_filter.mp (allowed.max'_mem ⟨1,one⟩)
  have qq : 1 ≤ q := Finset.le_max' allowed _ one
  have lt : q < s.T := by
    by_contra! lt
    have eq : capacity m v s q = terminals v s := by
      simp [capacity,Nat.sub_eq_zero_of_le lt]
    change terminals (u+1) s ≤ capacity m v s q at lb
    rw [eq] at lb
    exact not_le.mpr (Nat.mul_lt_mul_of_pos_left (s.B_strictMono (by omega : v < u+1))
      s.N_pos) lb
  refine ⟨q,qq,lt,lb,?_⟩
  have low : capacity m v s (q+1) < terminals (u+1) s := by
    by_contra! hc
    have mem : q+1 ∈ allowed := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hc⟩
    have : q+1 ≤ q := Finset.le_max' allowed _ mem
    omega
  rw [capacity_step _ lt,show u+2 = u+1+1 from rfl, terminal_step (u+1)]
  exact Nat.mul_le_mul (by rw [s.B_one]; exact Nat.pow_le_pow_right (by decide) hm) low.le

theorem reserve_after (m : ℕ) {p : Params} (reserve : 4*p.a*p.K ≤ s.B 1) :
    p.q * terminals posts s ≤ capacity m last s s.T ∧
    4*p.a*p.K * terminals posts s ≤ capacity m last s s.T := by
  have h : 2 ≤ s.B 1 := by
    rw [s.B_one]
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ s.T from s.T_pos)
  have q : p.q ≤ s.B 1 * s.B 1 := by
    calc
      _ ≤ 4*p.a * (p.K*2) := Nat.mul_le_mul_left _ (by have := p.kpos; omega)
      _ ≤ _ := by rw [←mul_assoc]; exact Nat.mul_le_mul reserve h
  have lt : 4*p.a*p.K ≤ p.q := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have top : p.q * terminals posts s ≤ capacity m last s s.T := by
    simp only [capacity, Nat.sub_self, pow_zero, one_mul]
    apply le_trans _ (terminal_mono s levels.1)
    rw [show posts+2=posts+1+1 from rfl,terminal_step (posts+1),terminal_step,←mul_assoc]
    exact Nat.mul_le_mul_right _ q
  exact ⟨top,(Nat.mul_le_mul_right _ lt).trans top⟩

def atWidth (q r : ℕ) := if r<q then 100 else 10000

/-- Each round requests only its actual width, with the same layer and
height constants as the two-list implementation. -/
def tests (m step start q : ℕ) (s : Scale) : Prop :=
  ∀ r < s.T,
    let a := wireBlocks m step s (atWidth q r) r
    let D := branchDenom (4*Separator.cutCap (12*2^(m+1)))
    start ≤ a → Patch.Layer D (needed m) (D*step*a)

theorem obtain_patch (m step start q : ℕ) (hp : 0<step)
    (h : tests m step start q (trialScale m step start)) :
    let s := trialScale m step start
    ∀ r < s.T, (window m).CanPatch (width (atWidth q r) s r) := by
  let K := Separator.cutCap (12 * 2^(m+1))
  let p := window m
  intro s r hr
  have hs : Nat.log 2 (Patch.minWidth K step start) + 1 ≤ s.T := le_max_right (baseRounds m) _
  let t := atWidth q r
  have low : Patch.minWidth K step start ≤ s.B (t+1) := by
    refine le_trans ?_ (s.B_mono (show 1 ≤ t+1 by omega))
    rw [s.B_one]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
      (Nat.pow_le_pow_right (by decide) hs)
  have hw : Patch.minWidth K step start ≤ patchBits (width t s r) :=
    (low.trans (start_width t s r)).trans (Nat.le_mul_of_pos_left _ (by decide))
  intro V inst hV
  exact Patch.Ready.expand (K := K) (L := p.L) hp hw
    (h r hr) p.window_size hV

abbrev sepExp (m : ℕ) := Separator.labelExponent (12 * 2^(m+1))

def early (s : Scale) (m : ℕ) (i : ℕ) :=
  let p := window m
  steps p (width 100 s 0) (p.cap 100 s 0 * 1)
    (area m s 0) s.D 1 (terminals first s) 0 (sepExp m)
    (fun r => ceiling m last s (0+r)) (fun r => capacity m last s (0+r)) i

def late (s : Scale) (m q : ℕ) (i : ℕ) :=
  let p := window m
  steps p (width 10000 s q) (p.cap 10000 s q * 2^s.B 200)
    (area m s q) s.D (1+4*q) (terminals posts s) (terminals posts s) (sepExp m)
    (fun r => ceiling m last s (q+r)) (fun r => capacity m last s (q+r)) i

theorem both (m step start : ℕ) (hp : 0<step)
    (hm : 2*(first+1) ≤ m) :
    let s := trialScale m step start
    ∃ q, 0 < q ∧ q < s.T ∧
      terminals (first+1) s ≤ capacity m last s q ∧
      capacity m last s q ≤ terminals (first+2) s ∧
      (tests m step start q s →
        (∀ r < q, early s m r) ∧ (∀ r < s.T-q, late s m q r)) := by
  let p := window m
  let e := sepExp m
  intro s
  have two : max (p.threshold m first 100 e) (p.threshold m last 10000 e) ≤ s.T :=
    (le_max_right _ _).trans (le_max_left (baseRounds m) _)
  obtain ⟨lt,gt⟩ := max_le_iff.mp two
  have pA := p.sizes m first 100 s e rfl lt
  have pB := p.sizes m last 10000 s e rfl gt
  have hmt : m ≤ s.T := (max_le_iff.mp (max_le_iff.mp lt).2).1
  have mp : 0 < m := by omega
  obtain ⟨q,hq,lq,lo,hi⟩ := choose_between s m first last levels.2.1 hm hmt
  refine ⟨q,hq,lq,lo,hi,?_⟩
  intro pass
  have patch := obtain_patch _ _ _ _ hp pass
  constructor
  · unfold early
    refine schedule (a:=0) (l:=q) (i:=1) (d:=1) pA lt levels.2.1 mp (by decide) (by decide) (by decide) (Nat.one_le_pow _ _ (by decide)) (by decide) (by simpa using lq.le)
      (by simp) ?_ ?_
    · rw [Nat.zero_add]
      rw [terminal_step] at lo
      exact (Nat.mul_le_mul_right _ pA.reserve).trans lo
    intro j _ hj
    have hq' : j<q := by simpa using hj
    intro V inst
    simpa only [atWidth,ite_eq_left hq'] using @patch j (lt_trans hq' lq) V inst
  · unfold late
    have after : p.q * terminals posts s ≤ capacity m last s s.T ∧
        4*p.a*p.K * terminals posts s ≤ capacity m last s s.T := by
      exact reserve_after m pB.reserve
    refine schedule (a:=q) (l:=s.T-q) (i:=200) pB gt le_rfl mp le_rfl (by decide) (Nat.pow_pos (by decide)) le_rfl (by decide)
      (Nat.add_sub_of_le lq.le).le
      ?_ ?_ ?_
    · rw [Nat.add_sub_of_le lq.le]; exact after.1
    · rw [Nat.add_sub_of_le lq.le]; exact after.2
    intro j hj hu
    rw [Nat.add_sub_of_le lq.le] at hu
    intro V inst
    simpa only [atWidth,ite_eq_right (not_lt.mpr hj)] using @patch j hu V inst

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params
open scoped Classical
variable {s : Scale} {m q b : ℕ} {D : Type} {p : Params}
set_option exponentiation.threshold 5000

theorem constant_read {Y I : Type} [Fintype I] (U : Unit → Kit b D)
    (t : ∀ x, (U x).R → Multiset Y) (G : CostGate D) (x : I → Fin b → Bool) (j : ℤ) :
    read (b := fun _ => b) (fun _ : I => ()) U t G x j (fun _ => True) =
    bundleValue (fun _ : I => U ()) G x j := by
  simp only [read,Step.selected,CostGate.coeff,bundleValue,bill,ite_mul,zero_mul,↓reduceIte]

def frontGate (m : ℕ) (s : Scale) (q : ℕ) : CostGate (axes Unit q) :=
  gateAt (window m) (width 100 s 0) (fun r => ceiling m last s (0+r)) Init.gate q

theorem initial (A : Slab b) (hb : 0<b) (hs : A.Small (s.B m) (s.B 100))
    (hq : 0 < q) (sz : (window m).Sizes m first 100 s (sepExp m))
    (sched : ∀ i<q, early s m i) :
    ∃ U : Kit b (axes Unit q),
      Well U (window m).K (width 100 s q) ((window m).cap 100 s q) (area m s q) ∧
      GateOK (frontGate m s q) s.D ∧
      ∀ {I : Type} [Fintype I] (x : I → Fin b → Bool) (j : ℤ), j ≤ 0 →
        (∑ _ : I, b) ≤ terminals first s → Fintype.card I ≤ terminals last s →
        Near (err (2 * ceiling m last s q))
          ((2:ℝ)^j * ((∏ i, A.value (x i) : ℤ) : ℝ))
          (bundleValue (fun _ : I => U) (frontGate m s q) x j) ∧
        Budgeted (fun _ : I => U) (frontGate m s q) x j (window m).q (capacity m last s q)
          (fun v => -(s.D:ℤ) ≤ v) := by
  let U (_ : Unit) := Init.kit A hb hs
  let t (x : Unit) (_ : (U x).R) : Multiset Empty := 0
  have h : ∀ x, Well (U x) (window m).K (width 100 s 0)
      ((window m).cap 100 s 0 * 1) (area m s 0) := by
    intro x
    simp only [area,width,pow_zero,one_mul]
    exact Init.well A hb hs sz.initial
  have good : GateOK Init.gate s.D :=
    ⟨fun _ => by simp [Init.gate],fun _ => by simp [Init.gate],rfl,rfl⟩
  have count : b ≤ area m s 0 := by
    simp only [area,pow_zero,one_mul]
    exact (show b ≤ Nat.card A.V from by
      simpa using Nat.card_le_card_of_injective _ A.panel.root_injective).trans hs.size
  obtain ⟨V,g,_,hv,gate,hread⟩ :=
    run (b := fun _ => b) (B := terminals first s) (R:=0)
      (N:= fun r => ceiling m last s (0+r)) (C:=fun r => capacity m last s (0+r))
      (e:=sepExp m) U t Init.gate h good (by simp [t]) (by simp)
      (fun _ => count) (Separator.log_scheme (12 * 2^(m+1))).2 q
      (by simpa only [early,Nat.card_eq_fintype_card,Fintype.card_unit] using sched)
  refine ⟨V (),?_,gate,?_⟩
  · simpa only [area,cap,width,Nat.mul_one,pow_zero,one_mul] using hv ()
  intro I inst x j hj term card
  have start (u : ∀ i : I, (U ()).Cfg (x i)) :
      volume (window m).q u ≤ capacity m last s (0+0) := by
    apply le_trans (Finset.sum_le_sum (fun i _ => Init.mass A hb hs _ (u i)))
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,capacity,Nat.sub_zero,← pow_mul,← s.B_eq,mul_comm]
    exact Nat.mul_le_mul_left _ card
  obtain ⟨near,_,cost⟩ := hread (fun _ : I => ()) x j (fun _ => True)
    term (by intro z _; have hz : ∀ i, z i = 0 := fun i => Subsingleton.elim _ _;simp [hz])
    (fun u _ _ => start u)
  rw [constant_read,constant_read] at near
  have first := Init.bundle (fun _ : I => A) (fun _ => hb) (fun _ => hs) (x := x) hj
  unfold U at near
  rw [first] at near
  exact ⟨by simpa [frontGate] using near,by simpa [frontGate] using cost hq⟩

def bus (m : ℕ) (s : Scale) (q : ℕ) (U : Kit (RingHost.arity s) (axes Unit q)) : RingHost.Bus s :=
  {D := axes Unit q, kit := U, gate := frontGate m s q}

def woven (m : ℕ) (s : Scale) (q : ℕ) (U : Kit (RingHost.arity s) (axes Unit q)) (x : s.Input) :=
  ∑ c : RingHost.Call s, bundleValue (fun _ => U) (frontGate m s q) (RingHost.query s x c) (RingHost.shift s c.1)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params
open scoped Classical
set_option exponentiation.threshold 5000
variable {s : Scale} {m q : ℕ} {Y : Type} [Fintype Y]

abbrev FinalD (s : Scale) (q : ℕ) := axes (axes Unit q) (s.T-q)

def backGate (m : ℕ) (s : Scale) (q : ℕ) : CostGate (FinalD s q) :=
  gateAt (window m) (width 10000 s q)
    (fun r => ceiling m last s (q+r)) (frontGate m s q) (s.T-q)

theorem final_dim (h : q ≤ s.T) : Nat.card (FinalD s q) = 1+4*s.T := by
  rw [FinalD,card_axes,card_axes,Nat.card_eq_fintype_card,Fintype.card_unit]
  omega

/-- Read a bundle of single-root panels with arbitrary display checks. -/
def groups {D : Type} {I : Type} [Fintype I]
    (U : Kit 1 D) (f : U.R → Multiset Y) (G : CostGate D)
    (j : ℤ) (P : (I → Multiset Y) → Prop) :=
  read (b := fun _ : Unit => 1) (fun _ : I => ()) (fun _ => U) (fun _ => f)
    G (fun _ _ => false) j P

theorem back (sz : (window m).Sizes m last 10000 s (sepExp m))
    (hm : 10^950 ≤ m) (lt : q < s.T)
    (hg : GateOK (frontGate m s q) s.D)
    (sched : ∀ r<s.T-q, late s m q r)
    (U : Kit 1 (axes Unit q)) (t : U.R → Multiset Y)
    (marked : ∀ r, (t r).card ≤ 1)
    (labels : Fintype.card Y ≤ 2^s.B 200)
    (size : ∀ x (c : U.Cfg x), c.rows.card ≤ s.mesoSize)
    (cold : ∀ r, U.heat r = 0)
    (records : Nat.card U.R ≤ 2^s.B 200)
    (weight : ∀ r d, |U.charge r d| ≤ (2:ℤ)^s.B 200) :
    ∃ (V : Kit 1 (FinalD s q)) (g : V.R → Multiset Y),
      (∀ r, (g r).card ≤ 1) ∧
      GateOK (backGate m s q) s.D ∧
      Nat.card V.R ≤ 2^s.B 10100 ∧
      (∀ r d, |V.charge r d| ≤ (2:ℤ)^s.B 201) ∧
      ∀ {I : Type} [Fintype I] (j : ℤ) (P : (I → Multiset Y) → Prop),
        Fintype.card I ≤ terminals posts s →
        (∀ z, P z → (∑ i, (z i).card) ≤ terminals posts s) →
        (∀ u : I → U.Cfg (fun _ => false),
          P (fun i => (u i).rows.bind t) → (frontGate m s q).Accept j (bill u) →
          (∑ i, (u i).rows.card) ≤ capacity m last s q) →
        Near (err (2*(2*terminals last s))) (groups U t (frontGate m s q) j P)
          (groups V g (backGate m s q) j P) ∧
        (∀ u : I → V.Cfg (fun _ => false),
          (backGate m s q).Accept j (bill u) →
          (∑ i, (u i).rows.card) ≤ terminals last s ∧
          -(s.D:ℤ) ≤ (backGate m s q).exponent j (bill u) ∧
          (backGate m s q).exponent j (bill u) ≤ 0) := by
  let p := window m
  have nc : s.mesoSize ≤ area m s q :=
    (s.B_mono hm).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have bound : 2^s.B 200 ≤ p.cap 10000 s q * 2^s.B 200 :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by omega)) (s.B_pos _))
  have good : Well U p.K (width 10000 s q) (p.cap 10000 s q * 2^s.B 200)
      (area m s q) := by
    refine ⟨fun c => (size _ c).trans nc, fun r => (cold r).le.trans (Nat.zero_le _),?_,?_⟩
    · exact fun r d => (weight r d).trans (by exact_mod_cast bound)
    intro h
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (records.trans ?_)
    exact Nat.pow_le_pow_right (by decide)
      ((s.B_mono (by decide : 200 ≤ 10000+1)).trans
        ((start_width 10000 s q).trans (Nat.le_mul_of_pos_left _ (by omega))))
  obtain ⟨V,g,one,well,gate,cost⟩ :=
    run (b := fun _ : Unit => 1) (B := terminals posts s) (R := terminals posts s)
      (N := fun r => ceiling m last s (q+r)) (C := fun r => capacity m last s (q+r))
      (e := sepExp m) (fun _ => U) (fun _ => t) (frontGate m s q)
      (fun _ => good) hg (fun _ => marked) (labels.trans bound)
      (fun _ => (s.B_pos _).trans_le nc) (Separator.log_scheme (12*2^(m+1))).2
      (s.T-q) (by simpa only [late,card_axes,Nat.card_eq_fintype_card,Fintype.card_unit] using sched)
  have eqw : 4096^(s.T-q)*width 10000 s q = width 10000 s s.T := by
    rw [width,width,←mul_assoc,←pow_add,Nat.sub_add_cancel lt.le]
  have eqz : (p.K+2)^(s.T-q) * (p.cap 10000 s q * 2^s.B 200) =
      p.cap 10000 s s.T * 2^s.B 200 := by
    rw [cap,cap,←mul_assoc,←mul_assoc,←pow_add,Nat.sub_add_cancel lt.le]
  refine ⟨V (),g (),one (),gate,?_,?_,?_⟩
  · refine (well ()).card.trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [eqw]
    exact sz.final_width
  · intro r d
    refine ((well ()).charge r d).trans ?_
    have top : p.cap 10000 s s.T * 2^s.B 200 ≤ 2^s.B 201 := by
      refine (Nat.mul_le_mul_right _ sz.final_cap).trans ?_
      rw [←pow_add,show 201 = 200+1 from rfl,s.B_add]
      apply Nat.pow_le_pow_right (by decide)
      have ht : 2 ≤ s.B 1 := by
        rw [s.B_one]
        simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ s.T from s.T_pos)
      have h := s.B_mono (by decide : 1 ≤ 200)
      exact (show s.B 1 + s.B 200 ≤ s.B 200*2 by omega).trans (Nat.mul_le_mul_left _ ht)
    rw [eqz]
    exact_mod_cast top
  intro I inst j P count lim init
  have low (u : I → U.Cfg (fun _ => false)) :
      volume p.q u = ∑ i, (u i).rows.card := by simp [volume,Knit.mass,cold]
  obtain ⟨near,_,budget⟩ := cost (fun _ : I => ()) (fun _ _ => false) j P
    (by simpa using count) lim (fun u hp ha => (low u).le.trans (init u hp ha))
  have terminal : capacity m last s (q+(s.T-q)) = terminals last s := by
    rw [Nat.add_sub_of_le lt.le]
    simp [capacity]
  rw [ceiling,terminal] at near
  refine ⟨near,?_⟩
  intro u ha
  have b := budget (by omega) u ha
  rw [terminal] at b
  exact ⟨(size_le_volume p.qpos u).trans b.1, b.2, gate.nonpos ha⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params
open scoped Classical
set_option exponentiation.threshold 5000
variable {s : Scale} {m q : ℕ}

/-- Exact conditions at the switch. Here E
indexes the exterior data, I e the groups ordered by their public keys.
The last field asks for the same sparse additive presentation the old
verifier consumes. It says nothing about a numerical approximation. -/
structure Join (s : Scale) (m q : ℕ) (U : Kit (RingHost.arity s) (axes Unit q)) where
  Y : Type
  E : Type
  I : E → Type
  [ys : Fintype Y]
  [es : Fintype E]
  [gs : ∀ e, Fintype (I e)]
  j : E → ℤ
  P : s.Input → (e : E) → (I e → Multiset Y) → Prop
  A : Kit 1 (axes Unit q)
  tag : A.R → Multiset Y
  marked : ∀ r, (tag r).card ≤ 1
  labels : Fintype.card Y ≤ 2^s.B 200
  size : ∀ x (c : A.Cfg x), c.rows.card ≤ s.mesoSize
  cold : ∀ r, A.heat r = 0
  records : Nat.card A.R ≤ 2^s.B 200
  weight : ∀ r d, |A.charge r d| ≤ (2:ℤ)^s.B 200
  exterior : Fintype.card E ≤ 2^terminals last s
  count : ∀ e, Fintype.card (I e) ≤ terminals posts s
  displays : ∀ x e z, P x e z → ∑ i, (z i).card ≤ terminals posts s
  cap : ∀ x e (u : I e → A.Cfg (fun _ => false)),
    P x e (fun i => (u i).rows.bind tag) →
    (frontGate m s q).Accept (j e) (bill u) →
    (∑ i, (u i).rows.card) ≤ capacity m last s q
  regroup : ∀ x, woven m s q U x =
    ∑ e, groups A tag (frontGate m s q) (j e) (P x e)
  compile : ∀ (V : Kit 1 (FinalD s q)) (g : V.R → Multiset Y),
    (∀ r, (g r).card ≤ 1) → GateOK (backGate m s q) s.D →
    Nat.card V.R ≤ 2^s.B 10100 →
    (∀ r d, |V.charge r d| ≤ (2:ℤ)^s.B 201) →
    (∀ e (u : I e → V.Cfg (fun _ => false)),
      (backGate m s q).Accept (j e) (bill u) →
      (∑ i, (u i).rows.card) ≤ terminals last s ∧
      -(s.D:ℤ) ≤ (backGate m s q).exponent (j e) (bill u) ∧
      (backGate m s q).exponent (j e) (bill u) ≤ 0) →
    ∃ B : Soup s, B.Listed ∧ ∀ x,
      B.val x = ∑ e, groups V g (backGate m s q) (j e) (P x e)

attribute [instance] Join.ys Join.es Join.gs

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end
