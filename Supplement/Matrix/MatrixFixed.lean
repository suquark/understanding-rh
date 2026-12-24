module
public import Supplement.Matrix.MatrixLimit
public import RH.Prices.Places.Joint.JointGround
public import Supplement.Matrix.RawValuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One task, at the original pair of rational sites. Choose a mesh
retaining both sites, so the reading is literally the requested column. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords

variable {I : Type} [Fintype I]

theorem collapsed {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane)) (a : Plane)
    (s : I → K) (j : I) (h : s j ≠ 0)
    (bound : ∀ i, log (v (s i)) ≤ log (v (s j))) :
    ∀ᶠ u in G, r.real (Layout.wire a a I) (diag s) u = log (v (s j)) := by
  let L := Layout.wire a a I
  have pure : L.Pure (diag s) := by
    apply Layout.At.pure (s:=a)
    intro i k e
    exact congrArg _ (Prod.ext (e.1 rfl) (e.2 rfl))
  have hi : ∀ y, diag s y ≠ 0 → log (v (diag s y)) ≤ log (v (s j)) := by
    intro y hy
    unfold diag at *
    split
    · exact bound _
    · rename_i hne; simp [hne] at hy
  let M := Layout.subsingle Plane Unit
  let f : Unit → I × I := fun _ => (j,j)
  have sel : M.Local L f := fun _ _ _ _ => L.refl _ _
  have eq : diag s ∘ f = fun _ => s j := by funext; simp [diag,f]
  have nz : diag s ≠ 0 := Function.ne_iff.mpr ⟨(j,j),by simp [diag,h]⟩
  filter_upwards [r.pure_bound pure hi,r.laws.pull (diag s) sel,r.laws.scalar _ h]
    with u upper lower val
  rw [eq,read_of M (Function.ne_iff.mpr ⟨(),h⟩),read_of L nz,WithBot.coe_le_coe] at lower
  rw [read_of L nz,WithBot.coe_le_coe] at upper
  change r.val u (PriceDescent.scalar Plane h) ≤ _ at lower
  rw [val] at lower
  rw [r.on_live _ _ nz]
  exact upper.antisymm lower

variable {K : Subfield ℂ} [NumberField K]
  (Z : Kit K) (d : Unified.Task K) (p : ↥d.primes)

def fixedTrack : Probe.Track K := ⟨p.val, fun _ => d, fun _ => p.property⟩

theorem track_at : (fixedTrack d p).At (d.rate : ℝ) := ⟨fun _ => le_rfl,tendsto_const_nhds⟩

variable [PrimeBase K]

def atTask := Probe.varying Z (Probe.iso K) (fixedTrack d p) d.rate_real (track_at d p)

def entry (x y : Grid) (s : I → K) := ticket (Layout.wire (Survey.site x) (Survey.site y) I) (diag s)

def localPrice (x y : Grid) (s : I → K) (u : Unified.Row K) :=
  (d.rate:ℝ) * u.P d p (entry x y s)

theorem unsnap (x y : Grid) (s : I → K) (nz : diag s ≠ 0) (P : ℝ → Prop)
    (law : ∀ᶠ z in Probe.series Z, P ((atTask Z d p).real
      (Layout.wire (Survey.site x) (Survey.site y) I) (diag s) z)) :
    ∀ᶠ u in plus Z, P (localPrice d p x y s u) := by
  obtain ⟨n,h⟩ := eventually_atTop.1 ((Probe.level Z).mp law)
  let m := n + Named.Joint.coordinateLevel x + Named.Joint.coordinateLevel y
  have e : Obj.map (stepTo (Named.Joint.period m)) (entry x y s) = entry x y s := by
    let f := stepTo (Named.Joint.period m)
    have hx : f (Survey.site x) = Survey.site x := Named.Joint.retained (by unfold m; omega)
    have hy : f (Survey.site y) = Survey.site y := Named.Joint.retained (by unfold m; omega)
    let A := Layout.wire (Survey.site x) (Survey.site y) I
    have he : A.map f = A := by
      simp [A,Layout.wire,Layout.map_prod,Layout.map_atom,hx,hy]
    change Obj.map f (Raw.of A (diag s)).obj = (Raw.of A (diag s)).obj
    rw [←Raw.map_obj]
    change (Raw.of (A.map f) (diag s)).obj = _
    rw [he]
  filter_upwards [h (Named.Joint.period m)
    (le_trans (show n ≤ m from by unfold m; omega) (Named.Joint.period_ge m))] with u test
  rw [Family.on_live _ _ _ nz] at test
  change P ((d.rate:ℝ) * u.P d p (Obj.map (stepTo (Named.Joint.period m)) (entry x y s))) at test
  rwa [e] at test

omit [PrimeBase K] in
theorem int_rate (n : ℕ) (hn : n ≠ 0) :
    log (Heat.av p.val.isNonarchimedean d.rate_real (n:K)) =
      -((d.rate:ℝ)*log (p.val.resPrime.val:ℝ) * padicValNat p.val.resPrime.val n) := by
  let : Fact p.val.resPrime.val.Prime := ⟨p.val.resPrime.property⟩
  have h : p.val.abv p.val.resPrime.val < 1 := by
    rw [p.val.abv_resPrime]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.val.resPrime.property.one_lt)
  rw [Heat.log_av,Score.av_natCast p.val.isNonarchimedean h hn,log_pow,
    p.val.abv_resPrime,log_inv]
  ring

variable [Nonempty I]

def phi (p : ℕ) (s : I → ℕ) (t D : ℝ) :=
  formula (fun i => padicValNat p (s i)) (t*log p) D

theorem rational_diagonal (x y : Grid) (s : I → ℕ) (h : ∀ i, s i ≠ 0)
    (hd : 0 < dist (Survey.site x) (Survey.site y)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in plus Z,
      |localPrice d p x y (fun i => (s i:K)) u -
        phi p.val.resPrime.val s d.rate (dist (Survey.site x) (Survey.site y))| < ε := by
  have nz (i : I) : (s i : K) ≠ 0 := Nat.cast_ne_zero.mpr (h i)
  exact unsnap Z d p x y _ (live nz) (fun z =>
      |z-phi p.val.resPrime.val s d.rate (dist (Survey.site x) (Survey.site y))| < ε)
    (approx (atTask Z d p) _ _ _ (fun i => padicValNat p.val.resPrime.val (s i))
      nz (fun i => int_rate d p (s i) (h i)) rfl hd he)

omit [Nonempty I] in
theorem phi_eq (q : ℕ) (hq : 0 < q) (s : I → ℕ) (t D : ℝ) :
    phi q s t D = D * log (∑ i, (q:ℝ) ^ (-(t*padicValNat q (s i))/D)) := by
  unfold phi formula
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (by positivity : 0 < (q:ℝ))]
  congr 1
  ring

theorem rational_point (x : Grid) (s : I → ℕ) (h : ∀ i, s i ≠ 0) :
    ∀ᶠ u in plus Z,
      localPrice d p x x (fun i => (s i:K)) u =
        -((d.rate:ℝ) * log (p.val.resPrime.val:ℝ) *
          Finset.univ.inf' Finset.univ_nonempty (fun i => padicValNat p.val.resPrime.val (s i))) := by
  let f (i : I) := padicValNat p.val.resPrime.val (s i)
  obtain ⟨j,hj,eq⟩ := Finset.exists_mem_eq_inf' (s:=Finset.univ) Finset.univ_nonempty f
  have nz (i : I) : (s i : K) ≠ 0 := Nat.cast_ne_zero.mpr (h i)
  let v := Heat.av p.val.isNonarchimedean d.rate_real
  have bound (i : I) : log (v (s i:K)) ≤ log (v (s j:K)) := by
    have low : f j ≤ f i := eq ▸ Finset.inf'_le f (Finset.mem_univ i)
    have ln : (0:ℝ) ≤ log (p.val.resPrime.val:ℝ) :=
      log_nonneg (by exact_mod_cast p.val.resPrime.property.one_le)
    unfold v
    rw [int_rate d p _ (h i),int_rate d p _ (h j)]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr low)
      (mul_nonneg d.rate_real.le ln))
  have law := collapsed (atTask Z d p) (Survey.site x) (fun i => (s i:K)) j (nz j) bound
  rw [show Finset.univ.inf' Finset.univ_nonempty (fun i => padicValNat p.val.resPrime.val (s i)) = f j from eq]
  exact unsnap Z d p x x _ (live nz) (fun z => z =
    -((d.rate:ℝ)*log (p.val.resPrime.val:ℝ) * f j)) (law.mono fun _ e => e.trans (int_rate d p _ (h j)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
end
