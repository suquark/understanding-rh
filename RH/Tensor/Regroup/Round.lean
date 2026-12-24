module
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Option
public import RH.Tensor.Regroup.Filter

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open scoped Classical
open CutDeck Step

variable {Y : Type} [Fintype Y]

def code (m : Multiset Y) := (m.map fun v => (Fintype.equivFin Y v).val+1).sum

def decode (Y : Type) [Fintype Y] (i : ℕ) : Multiset Y :=
  if h : i-1 < Fintype.card Y then {(Fintype.equivFin Y).symm ⟨i-1,h⟩} else 0

theorem code_spec {m : Multiset Y} (hm : m.card ≤ 1) :
    code m ≤ Fintype.card Y ∧
    (showTag (code m)).bind (decode Y) = m ∧
    (showTag (code m)).card = m.card := by
  by_cases z : m.card = 0
  · rw [Multiset.card_eq_zero.mp z]
    simp [code,showTag]
  obtain ⟨v,rfl⟩ := Multiset.card_eq_one.mp (show m.card = 1 by omega)
  have h := (Fintype.equivFin Y v).isLt
  simp [code,showTag,decode,h]

theorem decoded_small (m : Multiset ℕ) (hm : m.card ≤ 1) :
    (m.bind (decode Y)).card ≤ 1 := by
  by_cases z : m.card=0
  · rw [Multiset.card_eq_zero.mp z]
    simp
  obtain ⟨v,rfl⟩ := Multiset.card_eq_one.mp (show m.card=1 by omega)
  rw [Multiset.singleton_bind]
  unfold decode
  split <;> simp

variable {D : Type} {b w Z n K S : ℕ} {U : Kit b D}

theorem prepare [Finite D] {rate e : ℕ} (h : Well U K w Z n)
    (hk : 0 < K) (hw : 4 ≤ w) (hb : b ≤ n) (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card (Option D)) ≤ 2^w)
    (t : U.R → Multiset Y) (ht : ∀ r, (t r).card ≤ 1) (hy : Fintype.card Y ≤ Z) :
    ∃ (L : CutDeck b (Option D) rate K)
      (e : ∀ x, L.full.Cfg x ≃ U.Cfg x)
      (f : L.R → Multiset Y),
      Ready L w Z n ∧ (∀ r, L.heat r = 0 → f r = 0) ∧ (∀ r, (f r).card ≤ 1) ∧
      ∀ (x) (c : L.full.Cfg x),
        (L.proj.cfg c).rows.bind f = (e x c).rows.bind t ∧
        L.full.weight c.rows = U.weight (e x c).rows ∧
        (∀ d, L.full.cost c.rows (some d) = U.cost (e x c).rows d) ∧
        L.full.cost c.rows none ≤ 0 ∧
        ∀ q, L.full.mass q c.rows ≤ U.mass q (e x c).rows +
          q * ((e x c).rows.bind t).card := by
  obtain ⟨L,E,g,ready,cold,bound,spec⟩ :=
    reset_marked h hk hw hb sep hsep hc (code ∘ t) (fun r => (code_spec (ht r)).1.trans hy)
  refine ⟨L,E,fun r => (g r).bind (decode Y),ready,fun r hr => by simp [cold r hr],
    fun r => decoded_small _ (bound r),?_⟩
  intro x c
  obtain ⟨h1,h2,h3,h4,h5⟩ := spec x c
  refine ⟨?_,h2,h3,h4,?_⟩
  · rw [← Multiset.bind_assoc,h1,Multiset.bind_assoc]
    exact congrArg (fun v => (E x c).rows.bind v) (funext fun r => (code_spec (ht r)).2.1)
  intro q
  refine (h5 q).trans ?_
  rw [Multiset.card_bind, Multiset.card_bind]
  simp only [Function.comp_def, fun r => (code_spec (ht r)).2.2, le_refl]

theorem gate_coeff {G : CostGate D} {c : D → ℤ} {t : Option D → ℤ} {j : ℤ}
    (eq : ∀ d, t (some d) = c d) (neg : t none ≤ 0) :
    (gate G).coeff j t = G.coeff j c := by
  have a : (gate G).Accept j t ↔ G.Accept j c := by
    constructor
    · intro h d
      rw [← eq d]
      exact h (some d)
    · rintro h (_|d)
      · simpa [gate] using neg
      · rw [eq d]
        exact h d
  simp only [CostGate.coeff,a,CostGate.exponent,show (gate G).τ = some G.τ from rfl,eq]

variable {X : Type} {b : X → ℕ} {p : Params} {e : ℕ}

def read {I : Type} [Fintype I] (a : I → X) (U : ∀ x, Kit (b x) D)
    (t : ∀ x, (U x).R → Multiset Y) (G : CostGate D)
    (bits : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (P : (I → Multiset Y) → Prop) : ℝ :=
  selected (fun i => U (a i)) G bits j (fun u => P (fun i => (u i).rows.bind (t (a i))))

/-- One checked step. All rows, charges and displays in the new library
are chosen before the number of groups, their inputs and their checks. -/
theorem round [Finite D] (U : ∀ x, Kit (b x) D)
    (t : ∀ x, (U x).R → Multiset Y) (G : CostGate D)
    (well : ∀ x, Well (U x) p.K w Z n) (hg : GateOK G S)
    (ht : ∀ x r, (t x r).card ≤ 1) (hy : Fintype.card Y ≤ Z)
    (hw : 12*p.K ≤ w) (hz : p.buffer w ≤ Z) (hb : ∀ x, b x ≤ n)
    (sep : SepScheme n p.rate p.K) (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead p.K e n Z (Nat.card (Option D)) ≤ 2^w)
    (patch : p.CanPatch w) (N : ℕ) (depth : p.depth w N ≤ S) :
    ∃ (V : ∀ x, Kit (b x) (Extended (Option D))) (s : ∀ x, (V x).R → Multiset Y),
      (∀ x r, (s x r).card ≤ 1) ∧
      (∀ x, Well (V x) p.K (4096*w) ((p.K+2)*Z) (12*n)) ∧
      GateOK (p.gate w N (gate G)) S ∧
      ∀ {I : Type} [Fintype I] (a : I → X)
        (bits : ∀ i, Fin (b (a i)) → Bool) (j : ℤ)
        (P : (I → Multiset Y) → Prop) (N' : ℕ),
        (∀ u : ∀ i, (U (a i)).Cfg (bits i),
          P (fun i => (u i).rows.bind (t (a i))) → G.Accept j (bill u) →
          volume p.q u + p.q * (∑ i, ((u i).rows.bind (t (a i))).card) ≤ N) →
        4*p.a*p.K * ∑ i, b (a i) ≤ N → N ≤ p.a*N' →
        Near (err (2*N)) (read a U t G bits j P)
          (read a V s (p.gate w N (gate G)) bits j P) ∧
        Budgeted (fun i => V (a i)) (p.gate w N (gate G)) bits j p.q N'
          (fun e => -(S:ℤ) ≤ e) := by
  have hw' : 4 ≤ w := by have := p.kpos; omega
  choose L E f ready cold small spec using fun x =>
    prepare (well x) p.kpos hw' (hb x) sep hsep hc (t x) (ht x) hy
  have wpos : 0 < w := by omega
  obtain ⟨A,g,hA,hg',step⟩ := marked_step ready patch (gate G) (ok hg) wpos f cold small
  refine ⟨fun x => (A x).output.full, fun x r => g x ((A x).output.proj.forget r),
    fun x r => hg' _ _,fun x => (hA x).well hw hz,p.gate_ok (ok hg) wpos depth,?_⟩
  intro I inst a bits j P N' bound ports slack
  let eqv := Equiv.piCongrRight (fun i => E (a i) (bits i))
  have hm (c : ∀ i, (L (a i)).full.Cfg (bits i)) :
      (fun i => ((L (a i)).proj.cfg (c i)).rows.bind (f (a i))) =
      (fun i => (eqv c i).rows.bind (t (a i))) :=
    funext fun i => (spec (a i) (bits i) (c i)).1
  have cost (c : ∀ i, (L (a i)).full.Cfg (bits i)) (d) :
      bill c (some d) = bill (eqv c) d := by
    rw [bill,bill, Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (spec (a i) (bits i) (c i)).2.2.1 d
  have mass_bound (c : ∀ i, (L (a i)).full.Cfg (bits i))
      (hp : P (fun i => ((L (a i)).proj.cfg (c i)).rows.bind (f (a i))))
      (ha : (gate G).Accept j (bill c)) : volume p.q c ≤ N := by
    rw [hm c] at hp
    have hold : G.Accept j (bill (eqv c)) := by
      intro d
      rw [← cost c d]
      exact ha (some d)
    refine le_trans ?_ (bound _ hp hold)
    rw [volume,volume,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (spec (a i) (bits i) (c i)).2.2.2.2 p.q
  obtain ⟨hn,hb'⟩ := step a bits j P N N' mass_bound ports slack depth
  refine ⟨?_,hb'⟩
  have old : checked a (fun x => (L x).toDeck) f (gate G) bits j P =
             read a U t G bits j P := by
    unfold checked read selected
    refine Fintype.sum_equiv eqv _ _ fun c => ?_
    have neg : bill c none ≤ 0 := by
      rw [bill,Finset.sum_apply]
      exact Finset.sum_nonpos fun i _ => (spec (a i) (bits i) (c i)).2.2.2.1
    have wt : (∏ i, (L (a i)).full.weight (c i).rows) =
        ∏ i, (U (a i)).weight (eqv c i).rows :=
      Finset.prod_congr rfl fun i _ => (spec (a i) (bits i) (c i)).2.1
    simp only [hm c,gate_coeff (G := G) (j := j) (cost c) neg,wt]
  rw [old] at hn
  simpa only [checked,read,Knit.Proj.cfg,Multiset.bind_map] using hn

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open scoped Classical

variable {D X Y : Type} {b : X → ℕ} {p : Params}
    {w Z n S B R e : ℕ} {N C : ℕ → ℕ}

/-- The public list gains one inert display coordinate and the existing
three tests. Its indexing and bounds never refer to the record library. -/
def axes (D : Type) : ℕ → Type
  | 0 => D
  | r+1 => Extended (Option (axes D r))

instance finiteAxes [Finite D] (r : ℕ) : Finite (axes D r) := by
  induction r with
  | zero => exact ‹Finite D›
  | succ r ih =>
    let := ih
    change Finite (Extended (Option (axes D r)))
    infer_instance

theorem card_axes [Finite D] (r : ℕ) : Nat.card (axes D r) = Nat.card D + 4*r := by
  induction r with
  | zero => simp [axes]
  | succ r ih =>
    rw [axes,extended_card]
    have h : Nat.card (Option (axes D r)) = Nat.card (axes D r)+1 := by
      let := Fintype.ofFinite (axes D r)
      simp [Nat.card_eq_fintype_card]
    omega

def gateAt (p : Params) (w : ℕ) (N : ℕ → ℕ) (G : CostGate D) :
    ∀ r, CostGate (axes D r)
  | 0 => G
  | r+1 => p.gate (4096^r*w) (N r) (gate (gateAt p w N G r))

/-- Conditions for a prescribed finite sequence of patch widths. -/
def steps (p : Params) (w Z n S d B R e : ℕ) (N C : ℕ → ℕ) (r : ℕ) : Prop :=
  let width := 4096^r*w
  let limit := (p.K+2)^r*Z
  12*p.K ≤ width ∧ p.buffer width ≤ limit ∧
  overhead p.K e (12^r*n) limit (d + 4*r + 1) ≤ 2^width ∧
  p.CanPatch width ∧ p.depth width (N r) ≤ S ∧
  C r + p.q*R ≤ N r ∧ 4*p.a*p.K * B ≤ N r ∧ N r ≤ p.a*C (r+1) ∧
  N (r+1) < N r

theorem run [Finite D] [Fintype Y] (U : ∀ x, Kit (b x) D)
    (t : ∀ x, (U x).R → Multiset Y) (G : CostGate D)
    (well : ∀ x, Well (U x) p.K w Z n) (hg : GateOK G S)
    (ht : ∀ x r, (t x r).card ≤ 1) (hy : Fintype.card Y ≤ Z)
    (hb : ∀ x, b x ≤ n)
    (sep : ∀ m, ∃ A : SepScheme m p.rate p.K, Nat.card A.alphabet ≤ (m+2)^e)
    (L : ℕ) (bounds : ∀ r < L, steps p w Z n S (Nat.card D) B R e N C r) :
    ∃ (V : ∀ x, Kit (b x) (axes D L)) (s : ∀ x, (V x).R → Multiset Y),
      (∀ x r, (s x r).card ≤ 1) ∧
      (∀ x, Well (V x) p.K (4096^L*w) ((p.K+2)^L*Z) (12^L*n)) ∧
      GateOK (gateAt p w N G L) S ∧
      ∀ {I : Type} [Fintype I] (a : I → X)
        (bits : ∀ i, Fin (b (a i)) → Bool) (j : ℤ)
        (P : (I → Multiset Y) → Prop),
        (∑ i, b (a i)) ≤ B → (∀ z, P z → (∑ i, (z i).card) ≤ R) →
        (∀ u : ∀ i, (U (a i)).Cfg (bits i),
          P (fun i => (u i).rows.bind (t (a i))) → G.Accept j (bill u) →
          volume p.q u ≤ C 0) →
        Near (err (2*N L)) (read a U t G bits j P)
          (read a V s (gateAt p w N G L) bits j P) ∧
        (∀ u : ∀ i, (V (a i)).Cfg (bits i),
          P (fun i => (u i).rows.bind (s (a i))) →
          (gateAt p w N G L).Accept j (bill u) → volume p.q u ≤ C L) ∧
        (0 < L → Budgeted (fun i => V (a i)) (gateAt p w N G L) bits j p.q (C L)
          (fun v => -(S:ℤ) ≤ v)) := by
  induction L with
  | zero =>
    refine ⟨U,t,ht,?_,hg,?_⟩
    · simpa [axes] using well
    · intro I inst a bits j P hb' hR init
      exact ⟨(Near.refl _).mono (err_nonneg _),init,by omega⟩
  | succ r ih =>
    obtain ⟨V,s,hs,hv,hG,before⟩ := ih fun i hi => bounds _ (Nat.lt_succ_of_lt hi)
    obtain ⟨hw,hZ,over,patch,dep,room,ports,shrink,drop⟩ := bounds r (by omega)
    have hc : Nat.card (Option (axes D r)) = Nat.card D + 4*r+1 := by
      let := Fintype.ofFinite (axes D r)
      rw [← card_axes]
      simp [Nat.card_eq_fintype_card]
    obtain ⟨sp,cap⟩ := sep (12^r*n)
    have hY := hy.trans (Nat.le_mul_of_pos_left Z (Nat.pow_pos (show 0<p.K+2 by omega) (n := r)))
    have hsize (x) := (hb x).trans (Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide : 0<12) (n := r)))
    obtain ⟨W,z,hz,hw',hG',step⟩ := Mark.round V s _ hv hG hs hY hw hZ hsize sp cap
      (by rw [hc];exact over) patch (N r) dep
    refine ⟨W,z,hz,?_,hG',?_⟩
    · simp only [pow_succ',mul_assoc]
      exact hw'
    intro I inst a bits j P portBound markerBound init
    obtain ⟨near,old,_⟩ := before a bits j P portBound markerBound init
    obtain ⟨here,next⟩ := step a bits j P (C (r+1)) (fun u hp ha =>
      (Nat.add_le_add (old u hp ha) (Nat.mul_le_mul_left p.q (markerBound _ hp))).trans room)
      ((Nat.mul_le_mul_left _ portBound).trans ports) shrink
    exact ⟨near.trans_budget here (by omega) (by omega),fun c _ ha => (next c ha).1,fun _ => next⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params

variable {s : Scale} {p : Params} {i d m z e w n t K x y r : ℕ}

/-- The exponents of code sizes are counted in the existing scale units. -/
private def Fits (s : Scale) (j x : ℕ) := x ≤ 2^s.B j

private theorem two (s : Scale) : 2 ≤ s.B 1 := by
  rw [s.B_one]
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s.T from s.T_pos)

private theorem Fits.mono (h : Fits s i x) {j : ℕ} (a : i ≤ j) : Fits s j x :=
  le_trans h (Nat.pow_le_pow_right (by decide) (s.B_mono a))

private theorem Fits.add (a : Fits s i x) (b : Fits s i y) : Fits s (i+1) (x+y) := by
  refine le_trans (Nat.add_le_add a b) ?_
  rw [← two_mul]
  rw [s.B_add]
  have q := two s
  refine le_trans (Nat.mul_le_mul_right _ (show 2 ≤ 2^s.B i by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (s.B_pos i))) ?_
  rw [← pow_add,← mul_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ q)

private theorem Fits.mul (a : Fits s i x) (b : Fits s i y) : Fits s (i+1) (x*y) := by
  refine le_trans (Nat.mul_le_mul a b) ?_
  rw [← pow_add, ← mul_two, s.B_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (two s))

private theorem Fits.pow (a : Fits s i x) (b : y ≤ s.B 1) : Fits s (i+1) (x^y) := by
  refine le_trans (Nat.pow_le_pow_left a y) ?_
  rw [← pow_mul,s.B_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ b)

theorem overhead_bound (large : 1000 ≤ s.T) (hk : K ≤ s.T) (he : e ≤ s.T)
    (hi : 1 ≤ i) {Z : ℕ}
    (hn : n ≤ 2^s.B i) (hz : Z ≤ 2^s.B i) (hd : d ≤ s.B 1) :
    overhead K e n Z d ≤ 2^s.B (i+12) := by
  have t : s.T ≤ s.B 1 := by rw [s.B_one]; exact Nat.lt_two_pow_self.le
  have k : Fits s i K := hk.trans (t.trans ((s.B_mono hi).trans Nat.lt_two_pow_self.le))
  have f : Fits s i n := hn
  have g : Fits s i Z := hz
  have small (x : ℕ) (hx : x ≤ 1000) : Fits s i x :=
    (hx.trans large).trans (t.trans ((s.B_mono hi).trans Nat.lt_two_pow_self.le))
  have a := small 1 (by decide)
  have b := small 2 (by decide)
  have c := small 4 (by decide)
  have p2 := ((b.mul g).add (a.mono (by omega))).pow hd
  have p3 := ((k.add a).mono (by omega : i+1 ≤ i+3)).mul p2
  have p4 := (b.mono (by omega : i ≤ i+4)).mul p3
  have profile := ((f.add a).mono (by omega : i+1 ≤ i+5)).mul p4
  have cert1 := ((f.add f).add (b.mono (by omega))).pow (large.trans t)
  have cert2 := (f.add b).pow (he.trans t)
  have cert := cert1.mul (cert2.mono (by omega))
  have label := profile.mul (cert.mono (by omega))
  have first := label.mul (c.mono (by omega))
  have second := first.pow (show 4 ≤ s.B 1 by omega)
  have third := (label.mono (by omega : i+7 ≤ i+9)).mul second
  exact (third.add (b.mono (by omega))).pow (hk.trans t)

def capacity (m z : ℕ) (s : Scale) (r : ℕ) :=
  (2^m)^(s.T-r) * terminals z s

def ceiling (m z : ℕ) (s : Scale) (r : ℕ) :=
  2 * capacity m z s r

theorem capacity_step (r : ℕ) (h : r < s.T) :
    capacity m z s r = 2^m * capacity m z s (r+1) := by
  rw [capacity,capacity,show s.T-r=s.T-(r+1)+1 by omega,pow_succ',mul_assoc]

theorem capacity_pos (m z : ℕ) (s : Scale) (r : ℕ) :
    0 < capacity m z s r := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide)))
        (Nat.mul_pos s.N_pos (s.B_pos _))

theorem capacity_anti (m z : ℕ) (s : Scale) : Antitone (capacity m z s) := by
  intro i j h
  unfold capacity
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega))

theorem ceiling_le_quota (a : p.a = 2^(m+1)) (r : ℕ) {z' : ℕ} (hz : z ≤ z') :
    ceiling m z s r ≤ p.quota z' s r := by
  rw [ceiling,capacity,quota,←mul_assoc,mul_comm 2,mul_assoc]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) ?_
  · rw [a];exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [mul_comm]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (s.B_mono hz)) (two s)

theorem schedule {z' a l R B L : ℕ} (sz : p.Sizes m z' t s e)
    (large : p.threshold m z' t e ≤ s.T) (hz : z ≤ z') (hm : 0 < m)
    (hd : d ≤ 1 + 4*a) (hi : 1 ≤ i) (hL : 0 < L) (huL : L ≤ 2^s.B i) (hc : i+13 ≤ t+1)
    (stop : a+l ≤ s.T)
    (reserve : p.q*R ≤ capacity m z s (a+l))
    (term : 4*p.a*p.K*B ≤ capacity m z s (a+l))
    (patch : ∀ j, a ≤ j → j < a+l → p.CanPatch (width t s j)) :
    ∀ r < l, steps p (width t s a) (p.cap t s a * L)
      (area m s a) s.D d B R e
      (fun u => ceiling m z s (a+u)) (fun u => capacity m z s (a+u)) r := by
  intro r hr
  have hr' : a+r < s.T := by omega
  have hwidth : 4096^r * width t s a = width t s (a+r) := by
    simp [width, Nat.add_comm a r, pow_add, mul_assoc]
  have harea : 12^r * area m s a = area m s (a+r) := by
    simp [area, Nat.add_comm a r, pow_add, mul_assoc]
  have hcap : (p.K+2)^r * (p.cap t s a * L) = p.cap t s (a+r) * L := by
    simp [cap, Nat.add_comm a r, pow_add, mul_assoc]
  simp only [threshold,max_le_iff] at large
  obtain ⟨h1000,hM,_,_,he,hK,-⟩ := large
  have vo := capacity_anti m z s (show a+r ≤ a+l by omega)
  have change := capacity_step (m := m) (z := z) _ hr'
  unfold steps
  rw [hwidth,hcap,harea]
  dsimp only
  refine ⟨sz.basic.trans (start_width ..),?_,?_,patch _ (by omega) (by omega),?_,?_,?_,?_,?_⟩
  · refine le_trans ?_ (Nat.le_mul_of_pos_right _ hL)
    have hstart : s.B (t+50) ≤ p.cap t s (a+r) := by
      simpa [cap] using p.cap_mono t s (Nat.zero_le (a+r))
    refine le_trans ?_ (sz.buffer.trans hstart)
    unfold buffer patchBits
    gcongr
    exact width_mono _ _ hr'.le
  · have ha : Fits s 1 (area m s (a+r)) :=
      ((Cost.const (show 12 ≤ s.T by omega)).pow hr'.le |>.mul (Cost.B hM)).close (by decide)
    have hbase : Fits s 1 (p.cap t s (a+r)) :=
      (p.cap_mono t s hr'.le).trans sz.final_cap
    have hp : Fits s (i+1) (p.cap t s (a+r) * L) := (hbase.mono hi).mul huL
    have hdim : d+4*r+1 ≤ s.B 1 := by
      refine le_trans ?_ (Cost.below (d := 2) s (by decide)).le
      rw [pow_two]
      exact (show d+4*r+1 ≤ 6*s.T by omega).trans (Nat.mul_le_mul_right _ (by omega))
    exact (overhead_bound h1000 (by omega) he (by omega : 1 ≤ i+1)
      (ha.mono (by omega)) hp hdim).trans (Nat.pow_le_pow_right (by decide)
        ((s.B_mono hc).trans (start_width _ _ _)))
  · refine le_trans ?_ sz.depth
    have v := (ceiling_le_quota (s := s) sz.shrink (a+r) hz).trans
      (p.quota_anti z' s (Nat.zero_le _))
    unfold depth patchBits
    gcongr
    exact width_mono _ _ hr'.le
  · rw [ceiling,two_mul]
    exact Nat.add_le_add_left (reserve.trans vo) _
  · exact (term.trans vo).trans (Nat.le_mul_of_pos_left _ (by decide))
  · rw [ceiling,change,← mul_assoc,sz.shrink,pow_succ',Nat.add_assoc]
  · rw [ceiling,ceiling,change]
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    have hm' : 1 < 2^m := Nat.one_lt_two_pow (by omega)
    simpa [Nat.add_assoc] using Nat.mul_lt_mul_of_pos_right hm' (capacity_pos m z s (a+r+1))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end
