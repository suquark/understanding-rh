module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Separation.SeparatorConstruction

public import RH.Tensor.Grammar.GrammarExpand
public import RH.Tensor.Planar.PatchFinish

/-!
# One step on a bundle and the common scale

Each old tuple has one family of lifts. The public gate bounds their
total volume and their numerical exponents. The marked iteration keeps
the same bounds when the displayed fields at the cut are prescribed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace Step

open Classical CutDeck

variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D))
    {x : ∀ i, Fin (b i) → Bool}

/-- The fiber of new configurations over an old tuple. -/
abbrev Fiber (c : ∀ i, (L i).Cfg (x i)) :=
  (i : I) → {u // (A i).back u = c i}

variable {c : ∀ i, (L i).Cfg (x i)}
  (P : ∀ i, (L i).Exhibit (c i))

/-- Parts across all slabs. -/
abbrev Parts := (i : I) × (P i).I

abbrev desc (s : Parts P) := (P s.1).d s.2

abbrev J (s : Parts P) := (A s.1).J (desc P s)

abbrev Choices := ∀ s, J A P s

abbrev alt (s : Parts P) (t : J A P s) := (A s.1).alt _ t

def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => J A P ⟨i,s⟩)).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))

/-- The new tuple from choices. -/
abbrev nextTuple (z : Choices A P) (i : I) :=
  (A i).expand (P i) (fun s => z ⟨i,s⟩)

abbrev Data (w : ℕ) := ∀ i, (P i).Data (p.bits w)

variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]

theorem parts_le : Fintype.card (Parts P) ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun i _ => (P i).parts).trans (size_le_volume p.qpos c)

theorem sum_mass : ∑ s, (desc P s).mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass p.q

theorem sum_terms : ∑ s, (desc P s).terms = ∑ i, b i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).terms

theorem sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost

theorem arity : p.rate * ∑ s, (desc P s).k ≤ volume p.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans (size_le_volume p.qpos c)

/-- Numerical accuracy uses only the four-port bound, even before sparsity. -/
theorem data_count (hv : volume p.q c ≤ N) :
    Fintype.card (Data P w) ≤ 2^(4 * p.bits w * N) := by
  have ports (i : I) : ∑ j, ((P i).d j).k ≤ 4 * (c i).rows.card := by
    rw [← (P i).size, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ((P i).d j).k_le
  rw [Fintype.card_pi]
  simp_rw [fun i => (P i).data_card (p.bits w)]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm 4,
    mul_assoc (p.bits w)]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  refine (Finset.sum_le_sum (fun i _ => ports i)).trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ ((size_le_volume p.qpos c).trans hv)

theorem volume_next (z : Choices A P) :
    volume p.q (nextTuple A P z) = ∑ s, (alt A P s (z s)).mass p.q := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (A i).mass (P i) p.q (fun s => z ⟨i,s⟩)

variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h

theorem bill_next (z : Choices A P) :
    bill (nextTuple A P z) =
      ∑ s, Params.tariff G (desc P s).cost ((desc P s).mass p.q) (alt A P s (z s)).e := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    ((A i).cost (P i) (fun s => z ⟨i,s⟩)).trans
      (Finset.sum_congr rfl fun _ _ => (h i).charge ..)

theorem accept_next (z : Choices A P) :
    (p.gate w N G).Accept j (bill (nextTuple A P z)) ↔
      G.Accept j (bill c) ∧ volume p.q c ≤ N ∧
      Combined p.C (patchBits w) N (G.exponent j (bill c))
        (fun s => (alt A P s (z s)).e) := by
  rw [bill_next P h, p.accept_sum, sum_mass, sum_cost]

theorem weight_old :
    ∏ i, (L i).weight (c i) =
      ∑ y : Data P w, ∏ s, (desc P s).value ((y s.1).get s.2) := by
  simp_rw [fun i => (P i).weight (p.wide (h i).ready)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

theorem weight_next (z : Choices A P) :
    ∏ i, (A i).output.weight (nextTuple A P z i) =
      ∑ y : Data P w, ∏ s, (alt A P s (z s)).value ((y s.1).get s.2) := by
  simp_rw [nextTuple, fun i => (A i).weight (P i) (fun d t => ((h i).alt d t).small)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

include P in
/-- Numerical value over an entire fiber. -/
theorem fiber (hw : 0 < w)
    (ha : G.Accept j (bill c)) (hv : volume p.q c ≤ N) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (bill c) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ))
      (∑ u : Fiber A c, (p.gate w N G).coeff j (bill (fun i => (u i).1)) *
        ((∏ i, (A i).output.weight (u i).1 : ℤ) : ℝ)) := by
  rw [← (equiv A P).sum_comp]
  change Near _ _
    (∑ z : Choices A P, (p.gate w N G).coeff j (bill (nextTuple A P z)) *
      ((∏ i, (A i).output.weight (nextTuple A P z i) : ℤ) : ℝ))
  simp_rw [bill_next P h, weight_next P h]
  rw [← sum_cost P, weight_old P h]
  exact p.joint_value
    (J := J A P) (Y := Data P w)
    (fun s => (desc P s).cost) (fun s => (desc P s).mass p.q)
    (fun s t => (alt A P s t).e)
    (fun y s => (desc P s).value ((y s.1).get s.2))
    (fun y s t => (alt A P s t).value ((y s.1).get s.2))
    hw (by rwa [sum_cost]) (by rwa [sum_mass])
    ((parts_le P).trans hv) (data_count P hv)
    (fun s => (h s.1).factor_count _) (fun _ s => (h s.1).factor_old ..)
    (fun _ s t => (h s.1).factor_alt ..) (fun _ s => (h s.1).exact_expansion ..)

theorem bound_next (hg : GateOK G S) (hw : 0 < w)
    (ht : 4*p.a*p.K * ∑ i, b i ≤ N) (z : Choices A P)
    (ha : (p.gate w N G).Accept j (bill (nextTuple A P z))) :
    p.a * volume p.q (nextTuple A P z) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (nextTuple A P z)) := by
  obtain ⟨h0,hv,hclip⟩ := (accept_next P h z).mp ha
  rw [volume_next, bill_next P h, p.exponent_sum, sum_cost]
  exact p.joint_shrink
    (fun s => (desc P s).mass p.q)
    (fun s => (desc P s).k)
    (fun s => (desc P s).terms)
    (fun s => (alt A P s (z s)).mass p.q)
    (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e)
    hw (by rwa [sum_mass]) ((arity P).trans hv)
    (by rwa [sum_terms]) (hg.nonpos h0) hclip
    (fun s => ((h s.1).alt _ (z s)).shrink)

theorem descend (u : Fiber A c)
    (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    G.Accept j (bill c) ∧ volume p.q c ≤ N := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  obtain ⟨ho,hv,-⟩ := (accept_next P h z).mp ha
  exact ⟨ho,hv⟩

theorem bounds (hg : GateOK G S) (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N)
    (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    p.a * volume p.q (fun i => (u i).1) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (fun i => (u i).1)) := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  exact bound_next P h hg hw ht z ha

theorem budgeted (hg : GateOK G S) (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N) {N' : ℕ}
    (hf : N ≤ p.a * N') (hd : p.depth w N ≤ S) :
    Budgeted (fun i => (A i).output.full) (p.gate w N G) x j p.q N'
      (fun e => -(S:ℤ) ≤ e) := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  let c i := (A i).back ((pr i).cfg (u i))
  obtain ⟨hv,he⟩ := bounds h hg hw ht (c := c)
    (fun i => ⟨(pr i).cfg (u i),rfl⟩) ha
  exact ⟨Nat.le_of_mul_le_mul_left (hv.trans hf) p.apos, le_trans (by omega) he⟩

end Step

/-! ## The round schedule -/

namespace Params

variable (p : Params)

/-- Area allowance per slab, after `r` rounds. -/
def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m

def width (t : ℕ) (s : Scale) (r : ℕ) := 4096^r * s.B (t+1)

def cap (t : ℕ) (s : Scale) (r : ℕ) := (p.K+2)^r * s.B (t+50)


def terminals (z : ℕ) (s : Scale) := s.N * s.B z

def quota (z : ℕ) (s : Scale) (r : ℕ) :=
  p.a^(s.T-r) * (terminals z s * s.B 1)

/-- All fixed-scale conditions we will need, on top of the graphical inputs
and patch and separator rules. The shrink factor will be `2^(m+1)`.
Depth and charge capacity are checked at worst parameter settings. -/
structure Sizes (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  final_width : (p.K+1) * width t s s.T ≤ s.B (t+100)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)

variable (m z t : ℕ) (s : Scale)

theorem width_mono : Monotone (width t s) := by
  intro x y h
  unfold width
  gcongr

theorem start_width (r) : s.B (t+1) ≤ width t s r := by
  simpa [width] using width_mono t s (Nat.zero_le r)

theorem cap_mono : Monotone (p.cap t s) := by
  intro x y h
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)

theorem quota_anti : Antitone (p.quota z s) := by
  intro x y h
  unfold quota
  gcongr
  exact p.apos

/-! ## Bounds at one explicitly chosen scale -/

/-- At this scale, d records a bound on the exponent of the cost x. -/
def Cost (s : Scale) (d x : ℕ) : Prop := x ≤ 2^(s.T^d)

namespace Cost

variable {s : Scale} {d e x y : ℕ}

theorem const (hx : x ≤ s.T) : Cost s 1 x := by
  simpa [Cost] using hx.trans Nat.lt_two_pow_self.le

theorem B {i : ℕ} (h : i ≤ s.T) : Cost s 2 (s.B i) := by
  unfold Cost
  rw [s.B_eq, pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

set_option exponentiation.threshold 5000 in

theorem mul (hx : Cost s d x) (hy : Cost s e y) : Cost s (d+e+1) (x*y) := by
  unfold Cost at *
  have hs : 2 ≤ s.T := lt_of_le_of_lt
    (Nat.one_le_pow _ _ (by decide : 0 < 10) : 1 ≤ horizon) s.horizon_lt_T
  have left := hx.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (Nat.le_add_right d e)))
  have right := hy.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (Nat.le_add_left e d)))
  refine (Nat.mul_le_mul left right).trans ?_
  rw [← pow_add, ← mul_two, pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)

theorem pow_aux (hx : Cost s d x) (hy : y ≤ s.T^e) : Cost s (d+e) (x^y) := by
  unfold Cost at *
  rw [pow_add, pow_mul]
  exact (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hy)

theorem pow (hx : Cost s d x) (hy : y ≤ s.T) : Cost s (d+1) (x^y) :=
  hx.pow_aux (by simpa using hy)

set_option exponentiation.threshold 5000 in
theorem below (s : Scale) (h : d ≤ 1000) : s.T^d < s.B 1 :=
  lt_of_le_of_lt
    (Nat.pow_le_pow_right s.T_pos (h.trans
      (show 10^3 ≤ horizon by
        unfold horizon
        exact Nat.pow_le_pow_right (by decide) (by decide))))
    s.T_small

theorem close (hx : Cost s d x) (h : d ≤ 1000) : x ≤ 2^(s.B 1) :=
  le_trans hx (Nat.pow_le_pow_right (by decide) (below s h).le)

end Cost

theorem width_end : width t s s.T = s.B (t+13) := by
  unfold width
  rw [show t+13 = 12+(t+1) by omega, s.B_add 12, s.B_eq 12, pow_mul]
  rfl

theorem width_slack (C Z : ℕ) (h : Z+C ≤ s.B 1) :
    Z + C * width t s s.T ≤ s.B (t+14) := by
  rw [width_end, show t+14 = 1+(t+13) by omega, s.B_add 1]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (s.B_pos _)) _

theorem initial_slack (h : m ≤ s.T) :
    s.B m * 2^(s.B t) ≤ 2^(s.B (t+1)) := by
  rw [s.B_eq m, ← pow_add, s.B_add]
  have h' : m*s.T+1 ≤ s.B 1 :=
    lt_of_le_of_lt (show m*s.T ≤ s.T^2 by rw [pow_two]; gcongr)
      (Cost.below s (by decide))
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (Nat.mul_le_mul_left _ h')
  rw [mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (s.B_pos _)) _

/-- All constants needed before any patch or integer test is inspected. -/
def threshold (e : ℕ) : ℕ :=
  max 1000 (max m (max z (max (t+50) (max e (max (p.K+4) (max p.a (max (4*(p.C+2))
    (max (4*p.a*p.K) (max (12*p.K) (p.K*p.q^p.K + p.B + (p.L+p.L)*2))))))))))

set_option exponentiation.threshold 1000 in
theorem sizes (e : ℕ) (ha : p.a = 2^(m+1)) (large : p.threshold m z t e ≤ s.T) :
    p.Sizes m z t s e := by
  simp only [threshold, max_le_iff] at large
  obtain ⟨h1000,hm,hz,ht,he,hK,ha',hL,hres,hbasic,hbuf⟩ := large
  have h1 : s.T ≤ s.B 1 := by rw [s.B_one]; exact Nat.lt_two_pow_self.le
  have ht' : t+13 ≤ s.T := by omega
  have two := Cost.const (show 2 ≤ s.T by omega)
  have cap := ((Cost.const (show p.K+2 ≤ s.T by omega)).pow (le_refl s.T)).mul (Cost.B ht)
  have x := (Cost.const hL).mul (two.mul (Cost.B ht'))
  have y := ((Cost.const ha').pow (le_refl s.T)).mul ((Cost.B hz).mul (Cost.B (show 1 ≤ s.T from s.T_pos)))
  have hdep := (x.mul y).close (by decide)
  have hb : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨ha,hres.trans h1,initial_slack m t s hm,hbasic.trans (h1.trans hb),?_,?_,
    ?_,cap.close (by decide)⟩
  · rw [buffer, patchBits, ← mul_assoc]
    exact (width_slack t s _ _ (hbuf.trans h1)).trans (s.B_mono (by omega))
  · have h' : 2^(s.B 1) ≤ s.N :=
      Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))
    rw [width_end, depth, patchBits, quota, terminals, Nat.sub_zero, Scale.D, pow_two]
    exact le_of_eq_of_le (by ac_rfl) (Nat.mul_le_mul_left s.N (hdep.trans h'))
  · rw [← zero_add ((p.K+1) * width t s s.T)]
    exact (width_slack t s (p.K+1) 0 ((show 0+(p.K+1) ≤ s.T by omega).trans h1)).trans
      (s.B_mono (by omega))

end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

def window (m : ℕ) : Grammar.Params :=
  ⟨2^(m+1), Separator.cutCap (12 * 2^(m+1)), Nat.pow_pos (by decide),
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)⟩

def needed (m : ℕ) : ℕ :=
  let K := Separator.cutCap (12 * 2^(m+1))
  let p := window m
  Patch.required K p.L

open Grammar.Params

/-- The table and separator constants are independent of the starting length. -/
def baseRounds (m : ℕ) :=
  let p := window m
  let e := Separator.labelExponent (12*2^(m+1))
  max (powerCap 1 horizon)
    (max (p.threshold m (peak+10^10) 100 e) (p.threshold m (peak - gap / 2) 10000 e))

def chosen (m initial : ℕ) : Scale :=
  ⟨max (baseRounds m) (Nat.log 2 initial + 1), (le_max_left ..).trans (le_max_left ..)⟩

/-- Count the complete blocks at the width requested in this round. -/
def wireBlocks (m step : ℕ) (s : Scale) (t r : ℕ) :=
  Patch.Polygon.blocksAt (4*Separator.cutCap (12*2^(m+1))) step (Grammar.patchBits (width t s r))

def trialScale (m step start : ℕ) : Scale :=
  let K := Separator.cutCap (12 * 2^(m+1))
  chosen m (Patch.minWidth K step start)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
