module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Sensors.ProductFormula
public import RH.Bounds.PrimePowers.Gain.Thermal
import RH.Bounds.PrimePowers.Gain.Variation
import all RH.Bounds.PrimePowers.Gain.Perturb
import RH.Primes.Bands.FrobAPI

/-!
# One price coordinate per rational prime

The same rational prime offers the same local shift at each place above it.
At each mesh center the intercept is a convex combination of prime prices.
The coefficient of a prime is its fraction of the total gain at the center.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open scoped Topology Classical

variable {goal : ℝ}

private def mix {J : Type} [Fintype J] (a x : J → ℝ) : ℝ :=
  (∑ p, a p * x p) / ∑ p, a p

/-- Nonnegative weights of positive total mass do not increase the maximum absolute value. -/
private lemma mix_bound {J : Type} [Fintype J] {a : J → ℝ}
    (ha : ∀ p, 0 ≤ a p) (hm : 0 < ∑ p, a p) (x : J → ℝ) :
    |mix a x| ≤ ‖x‖ := by
  rw [mix, abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm ‖x‖, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul, abs_of_nonneg (ha p)]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x p) (ha p)

private lemma mix_drop {J : Type} [Fintype J] [DecidableEq J] {a : J → ℝ}
    (ha : ∀ p, 0 ≤ a p) (hg : 0 < goal) (enough : goal ≤ ∑ p, a p)
    (x : J → ℝ) (p : J) {c : ℝ} (hc : 0 < c) :
    mix a x - mix a (x - c • (fun q => if q = p then goal else 0)) ≤ c * a p := by
  have pos := hg.trans_le enough
  simp only [mix,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_ite,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← sub_div,sub_sub_cancel,div_le_iff₀ pos]
  exact le_trans (by ring_nf; exact le_rfl : _ ≤ c * a p * goal)
    (mul_le_mul_of_nonneg_left enough (mul_nonneg hc.le (ha p)))

variable {R L : Type} {T : Sensors R L}
variable {peak goal : ℝ} {d u : T.I → ℝ}

private structure Geometry (T : Sensors R L)
    (allowed : Nat.Primes → Prop) (d : T.I → ℝ) (peak goal : ℝ) where
  keys : Finset Nat.Primes
  region : Set (keys → ℝ)
  radius : ℝ
  positive : 0 < radius
  inside (x : keys → ℝ) : ‖x‖ ≤ 2*radius → x ∈ region
  tent : (keys → ℝ) → T.I → Tent
  cut {θ} (h : θ ∈ region) (j) : (tent θ j).ValidCut (d j)
  bound {θ} (h : θ ∈ region) (j s) : (tent θ j).W s ≤ peak
  anchor {θ} (h : θ ∈ region) (j s) (hs : 0 < (T.tent j).W s) :
    (T.tent j).W s ≤ (tent θ j).W s
  shift {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (j s) :
    ((tent θ j).lower r).W s = (tent φ j).W s
  root (v : Nat.Primes) (hv : v ∈ keys) : allowed v
  requests : Nat.Primes → T.I → TagRequest
  cover {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    (v : Nat.Primes) (hv : v ∈ keys) (c : ℝ) (hc : 0 < c)
    (step : φ = θ - c • (fun q : keys => if q = ⟨v,hv⟩ then goal else 0))
    (j : T.I) : Covered v c (tent θ j) (tent φ j) (requests v j)

/-- The computation may use a known superset of the active primes.
One row is kept at every mesh position, including repeated weights. -/
private def modelOn {allowed : Nat.Primes → Prop} (hp : 0 < peak) (hg : 0 < goal)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (table : ∀ j, Table (d j) (u j))
    (D : Finset Nat.Primes) (usable : ∀ j i, Row (table j) goal i)
    (sub : ∀ j p i, p ∈ (table j).selected i → p ∈ D)
    (licensed : ∀ p ∈ D, allowed p) :
    Geometry T allowed d peak goal := by
  let N j := (table j).N
  let ρ j := (table j).ρ
  let δ j := (table j).δ
  let I := Σ j : T.I, Fin (N j + 2)
  let E (i : I) := (table i.1).selected i.2
  let n (i : I) := (table i.1).order
  have total (i : I) : goal ≤ ∑ p ∈ E i, n i p * dLog p := usable i.1 i.2
  let code (i : I) := primeCode D (E i) (n i)
  let a (i : I) (p : D) := (code i p : ℝ) * dLog p.val
  let P := fun j => (grid_perturb (N:=N j) hp (table j).positive (half_pos (table j).margin)
    (window j) (table j).fine)
  have ha (i : I) (p : D) : 0 ≤ a i p :=
    mul_nonneg (Nat.cast_nonneg _) (dLog_pos _).le
  have score (i : I) : goal ≤ ∑ p, a i p := by
    let A := fun p => ((if p ∈ E i then n i p else 0 : ℕ):ℝ) * dLog p
    apply (total i).trans_eq
    change _ = ∑ p ∈ D.attach, A p.val
    rw [D.sum_attach A,← Finset.sum_subset (s₁ := E i) (s₂ := D)]
    · exact Finset.sum_congr rfl fun p hp => by simp [A,hp,n]
    · intro p hp
      exact sub i.1 p i.2 hp
    · intro p _ hp; simp [A,hp]
  let slice (θ : D → ℝ) (j : T.I) := fun k => mix (a ⟨j,k⟩) θ
  -- The extra entry 1 also covers an empty batch of tents.
  let bound := fun z : Option T.I => z.elim (1:ℝ) fun j => (P j).radius
  let R := Finset.univ.inf' Finset.univ_nonempty bound
  have hR : 0 < R := by
    apply (Finset.lt_inf'_iff _).mpr
    rintro (_|j) _
    · exact one_pos
    · exact (P j).positive
  refine {
    keys := D
    region := {θ | ∀ j, slice θ j ∈ (P j).region}
    radius := R/2
    positive := half_pos hR
    inside := ?_
    tent θ j := (P j).tent (slice θ j)
    cut h j := (P j).cut (h j)
    bound h j := (P j).bound (h j)
    anchor h j := (P j).anchor (h j)
    shift := ?_
    root := ?_
    requests := fun p j => (table j).ticket (T.tent j) p
    cover := ?_
  }
  · intro θ hθ j
    apply (P j).inside
    intro i
    have hh : ‖θ‖ ≤ R := by linarith only [hθ]
    exact (mix_bound (ha ⟨j,i⟩) (hg.trans_le (score ⟨j,i⟩)) θ).trans
      (hh.trans (Finset.inf'_le bound (Finset.mem_univ (some j))))
  · intro θ φ h h' r hr he j s
    apply (P j).shift (h j) (h' j) hr _ s
    intro k
    simp only [slice,mix,he,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sub_div,
      mul_div_cancel_left₀ _ (hg.trans_le (score ⟨j,k⟩)).ne']
  · exact licensed
  intro θ φ h h' v hv c hc hstep j
  refine ⟨half_pos (table j).margin,?_⟩
  intro q hq
  obtain ⟨k,loss,hopen⟩ := (P j).loss (h j) (h' j) (q 0)
  obtain ⟨hs,close,hb⟩ := hopen ((le_max_left ..).trans_lt hq)
  unfold slice at loss
  rw [hstep] at loss
  have paid := loss.trans (mix_drop (ha ⟨j,k⟩) hg (score _) θ ⟨v,hv⟩ hc)
  rw [← hstep] at paid
  have hv' : v ∈ E ⟨j,k⟩ := by
    by_contra hn
    simp only [a,code,primeCode,ite_eq_right hn,Nat.cast_zero,zero_mul,mul_zero,sub_nonpos] at paid
    exact hq.not_ge (paid.trans (le_max_right ..))
  simp only [a,code,primeCode,ite_eq_left hv'] at paid
  refine ⟨(sub_le_iff_le_add'.mp paid).trans (add_le_add_left (le_max_right ..) _),?_⟩
  intro g hreq
  apply le_trans _ ((show (table j).request (T.tent j) v g from hreq) k hv' q hs close)
  dsimp only [Table.ticket]
  linarith only [hb]

/-- A tag covering a strict loss also pays for the same loss after
both profiles have been lowered. All requests and margins stay fixed. -/
private lemma Covered.lower {p : Nat.Primes} {c s : ℝ} {a b : Tent}
    {B : TagRequest} (h : Covered p c a b B) (hs : 0 ≤ s) :
    Covered p c (a.lower s) (b.lower s) B := by
  obtain ⟨hδ,loss⟩ := h
  refine ⟨hδ,?_⟩
  intro q hq
  simp only [Tent.W_lower,max_eq_left hs] at hq ⊢
  have hl : max 0 (b.W (q 0)) < a.W (q 0) := by
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hq
    exact max_lt (by linarith) (by linarith)
  obtain ⟨paid,slack⟩ := loss q hl
  have shift : max 0 (b.W (q 0)) ≤ max 0 (b.W (q 0)-s) + s := by
    exact max_le (add_nonneg (le_max_left ..) hs) (sub_le_iff_le_add.mp (le_max_right ..))
  refine ⟨by linarith only [paid,shift],fun g hg => ?_⟩
  exact (add_le_add (sub_le_self _ hs) le_rfl).trans (slack g hg)

private lemma lowered_cut {a : Tent} {s d : ℝ} (h : a.ValidCut d) :
    (a.lower s).ValidCut d := by
  refine ⟨h.1,?_,?_⟩
  · rw [Tent.f_lower]
    exact sub_nonpos.mpr (h.2.1.trans (le_max_right ..))
  · rw [Tent.f_lower,Tent.g_lower]
    exact sub_le_sub h.2.2 le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
