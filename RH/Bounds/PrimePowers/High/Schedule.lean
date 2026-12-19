module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Analysis.Windows.Dirichlet
public import RH.Bounds.PrimePowers.High.NumericHistory

public import Mathlib.Data.Nat.Log
public import RH.Bounds.PrimePowers.High.Repeat
public import RH.Bounds.PrimePowers.High.Parameters

/-!
# Interface for the scheduling theorem

This is the numerical part of the high sensor proof. Here we control the total
cost for every positive number of phases up to m³. Only the lower
estimate needs the mesh condition. See RoofPhases for coverage.
The connection with number theory and prices is only through

* prime excess on the given dilation band;
* one joint lower bound near zero for the two bands;
* a cost bound for adding a single block of batches in a situation of surplus.

We normalize cost and budget by the number of lanes. In the second and third stages
each block will be just one batch. We'll use a fixed upper bound 3 on total incremental
cost; no need to optimize constants or prove the cost tends to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

/-- Radius for the high sensors. Does not vary as `s.m` tends to infinity. -/
def radius (P : ScaleParams) : Radius where
  outer := min (1 / 4) (P.c / 4)
  outer_pos := lt_min (by norm_num) (by have := P.c_pos; positivity)
  outer_small := min_le_left ..

/-- A situation of surplus: throughout the windows of all new batches, there is
enough combined weight in the two bands.

Here `s.core` is the paper's `L°`, from the low sensors. The `boost` band records
half-radius cores of some already installed high sensors. -/
structure Surplus (s : Scale q P) (h : ℝ)
    (hist : Hist) (block : Block) (boost : Band) (gain lo hi : ℝ) : Prop where
  gain_ge : 2 ≤ gain
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  bounds : ∀ b ∈ block, b.scale ∈ Set.Icc lo hi
  /-- Within one window, a prime has the same role at all sampled points where it occurs. -/
  disjoint : ∀ b ∈ block, ∀ x ∈ b.window (radius P), ∀ y ∈ b.window (radius P),
    Disjoint (s.core.primes x) (boost.primes y)
  backing : ∀ b ∈ block, ∀ t ∈ boost.carrier, backed (radius P) hist b.stage t
  cutoff : ∀ b ∈ block, ∀ x ∈ b.window (radius P), ∀ p,
    p ∈ s.core.primes x → s.m < p.val
  enough : ∀ b ∈ block, ∀ x ∈ b.window (radius P),
    h + gain ≤ s.m * s.core.weight x dLog + boost.weight x dLog

def halfPair (r : Radius) (z : ℝ) : ℝ × ℝ :=
  (exp (z - r.inner / 2), exp (z + r.inner / 2))

/-- The old centers, their common degree and the lower bound J now
determine the actual shift. The test is uniform in the phase i. -/
def GridJoint (s : Scale q P) (d : ℕ) (n : ℕ) (period : ℝ)
    (pick : History.Select) : Prop :=
  ∀ a : History.Roots, a.positive → ∀ B : Band,
    B.intervals = a.centers.image (halfPair (radius P)) →
    ∀ J : ℕ, J ≤ pick a J ∧ ∀ i : ℕ,
      let z := phase n period i - pick a J * period
      ∀ x ∈ (Batch.mk .third z).window (radius P),
        s.m * (log q / d) + B.logLength / d - 1 ≤ s.m * s.core.weight x dLog + B.weight x dLog

/-- A finite installation plan records each old history, new block,
separation integer, interval and surplus. The endpoints are the new and
old histories, in that order. The last index bounds the total cost. -/
inductive Plan (s : Scale q P) (h : ℝ) :
    Hist → Hist → ℝ → Prop where
  | nil (hist) : Plan s h hist hist 0
  | add {hist : Hist} (K : ℕ) (fit : Fits (radius P) hist K)
      {block : Block} {boost : Band} {gain lo hi : ℝ}
      (sur : Surplus s h hist block boost gain lo hi) :
      Plan s h (block :: hist) hist
        (hi * chargeCap q s.m s.b hist.flatten.length K +
        8 * exp (-gain/2) * block.length * (hi/lo))
  | join {u v w a b} : Plan s h u v a → Plan s h v w b →
      Plan s h u w (a+b)
  | raise {u v a b} : Plan s h u v a → a ≤ b → Plan s h u v b

variable {r : Radius} {stage : Stage}

/-- One step uses exactly the shift from the numeric program. -/
def StageGrowth (r : Radius) (s : Scale q P) (h : ℝ)
    (base : Hist) (stage : Stage) (step : ℝ) (u : History.Round) : Prop :=
  ∀ (hist : Hist) (K : ℕ), Fits r hist K → base.flatten ⊆ hist.flatten →
    ∀ i : ℕ, hist.flatten.length = u.old + i →
      let a := u.shift i K
      let z := phase u.n (log u.ell) i - a * log u.ell
      K * exp z ≤ 1/2 ∧ Fits r ([⟨stage,z⟩] :: hist) (max K (2*u.ell^a)) ∧
      Plan s h ([⟨stage,z⟩] :: hist) hist step

variable {s : Scale q P} {h : ℝ} {base : Hist} {step : ℝ}
  {u : History.Round}

lemma StageGrowth.pool (grow : StageGrowth r s h base stage step u)
    (cap : ℝ) (n : ℕ) {K : ℕ} (fit : Fits r base K) (cap₀ : 1 ≤ (K:ℝ) * exp cap)
    (len : base.flatten.length = u.old) (hell : 1 < u.ell) (hw : 0 < u.n) :
    let p := u.run K n
    let a := p.pool u.n
    let hist := a.later stage ++ base
    K ≤ p.K ∧ Fits r hist p.K ∧ Pool r cap stage hist a.centers ∧
      a.centers.card = n ∧ Plan s h hist base (n * step) := by
  induction n with
  | zero =>
    have zero : Plan s h base base 0 := .nil base
    have emp : Pool r cap stage base ∅ := ⟨by simp,by simp,by simp⟩
    simp [History.Round.run,History.Cursor.pool,History.Roots.later,History.Roots.centers,
      History.Roots.keys,fit,emp,zero]
  | succ i ih =>
    let p := u.run K i
    let a := p.pool u.n
    let hist := a.later stage ++ base
    let j := u.shift i p.K
    let z := phase u.n (log u.ell) i - j * log u.ell
    have more : base.flatten ⊆ hist.flatten := by
      unfold hist
      rw [List.flatten_append]
      exact fun _ hx => List.mem_append_right _ hx
    have size : hist.flatten.length = u.old + i := by
      unfold hist
      rw [List.flatten_append,List.length_append,
        History.Roots.later_flat,History.Roots.length_block,len]
      change (u.run K i).values.length + u.old = _
      rw [History.Round.length_run,Nat.add_comm]
    obtain ⟨hL,fitL,hp,hn,hc⟩ := ih
    obtain ⟨hcap,fitM,hcost⟩ := grow hist p.K fitL more i size
    obtain ⟨hnew,hp'⟩ := hp.enlarge fitL (cap₀.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) (exp_pos _).le)) hcap
    have centers : ((u.run K (i+1)).pool u.n).centers = insert z a.centers := by
      simp only [History.Roots.centers,History.Roots.keys,History.Cursor.pool,
        History.Round.run,List.toFinset_cons,Finset.image_insert,History.phase_center hell hw]
      rfl
    have added : ((u.run K (i+1)).pool u.n).later stage ++ base = [⟨stage,z⟩] :: hist := by
      simp only [History.Roots.later,History.Cursor.pool,History.Round.run,List.map_cons,
        List.cons_append,History.phase_center hell hw]
      rfl
    dsimp only
    rw [centers,added]
    refine ⟨hL.trans (le_max_left ..),fitM,hp',by rw [Finset.card_insert_of_notMem hnew,hn],?_⟩
    · refine (hcost.join hc).raise ?_
      rw [Nat.cast_succ]
      exact le_of_eq (by ring)

def Admission (s : Scale q P) (d A : ℕ) (C : ℝ) : Prop :=
  ∀ (ell n : ℕ) (D : Finset (ℚ × ℚ)),
    s.H.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ))) →
    ∀ pick, GridJoint s d n (log ell) pick →
    BandExcess s.b s.m q s.H s.core d dLog →
      1 < ell → 0 < n → n ≤ s.m ^ 3 →
        let book := History.clusters q s.b s.m ell n A d pick D
        book.good ∧
          height s d C ≤ s.m * (q:ℝ) ∧ Plan s (height s d C) book.hist [] 3

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
