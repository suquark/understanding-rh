module
public import RH.Prices.Fractions.ScalePage

/-! First fix the dilation and the finite list of marks. Each old
price is read after the same change of coordinates and scale. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open CatLocal.Approx
open scoped Classical
namespace InsertRows
variable {K I : Type} [Field K] {A : Rows K I} {o x z p q : I}

namespace Diagram
open InsertRows.Uniform

variable (B : Diagram A o z (fun _ : Unit => x))

def sample (m : ℕ) (s : Finset V) : Rows K Plane :=
  (B.page s).read (B.atSite s ∘ site o z (fun _ : Unit => x) () ∘ shrink m) m
    (Nat.cast_nonneg _)

def scales : Filter (Uniform.Row K) :=
  (atTop : Filter ℕ).bind fun m =>
    (atTop : Filter (Finset V)).bind fun s => (B.sample m s).rows

instance live_scales : B.scales.NeBot := by
  constructor
  intro eq
  have bad : ∀ᶠ _ in B.scales, False := by rw [eq]; simp
  obtain ⟨_,h⟩ := (eventually_bind.mp bad).exists
  obtain ⟨_,r⟩ := (eventually_bind.mp h).exists
  exact r.exists.choose_spec

theorem at_scales {P : Distance Plane → Prop} :
    (∀ᶠ w in B.scales, P (distTable w)) ↔
    ∀ᶠ m : ℕ in atTop, ∀ᶠ d in B.tests, P (fun a b =>
      m * distance (o:=o) (z:=z) (x:=x) d (shrink m a) (shrink m b)) := by
  rw [scales,eventually_bind]
  apply eventually_congr
  refine Eventually.of_forall fun m => ?_
  rw [eventually_bind,B.holds]
  apply eventually_congr
  exact Eventually.of_forall fun s => Rows.read_iff

variable [Fintype I]

lemma recover (half : ExactHalf A o x z p q) {a b : V} (ha : a ∈ U) (hb : b ∈ U) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ d in B.tests,
      let D := distance (o:=o) (x:=x) (z:=z) d
      (m:ℝ) * D (shrink m (pt a)) (shrink m (pt b)) = D a b := by
  filter_upwards [eventually_ge_atTop 1,shrink_mem (pt a),shrink_mem (pt b)] with m pos l r
  have one : 1 ≤ (m:ℝ) := by exact_mod_cast pos
  have mp := zero_lt_one.trans_le one
  have f : 1/(m:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one mp).mpr one⟩
  have h := B.segment half l r ha hb f (by rw [shrink_sub,pair_sub,pair_pt,pair_pt])
  filter_upwards [h] with d e
  dsimp only
  rw [e,one_div,mul_inv_cancel_left₀ mp.ne']

theorem regular (half : ExactHalf A o x z p q)
    (l : A.sees fun D => D o x ≤ 1) (h : A.sees fun D => D o z ≤ 1)
    (j : A.sees fun D => D x z ≤ 1) : Regular B.scales where
  batch test := eventually_bind.mpr (Eventually.of_forall fun m =>
    eventually_bind.mpr (Eventually.of_forall fun s => test (B.sample m s)))
  pseudo := by
    apply (B.at_scales (P:=IsPseudo)).mpr
    refine Eventually.of_forall fun m => ?_
    filter_upwards [B.metric] with d r
    have law : IsPseudo (distance (o:=o) (z:=z) (x:=x) d) :=
      onList r (site o z (fun _ : Unit => x) ())
    refine ⟨fun a => by rw [law.self,mul_zero], fun a b => by rw [law.comm], fun a b c => ?_⟩
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (law.triangle ..) (Nat.cast_nonneg _)
  parallel a b c d t ht eq := by
    apply (B.at_scales (P:=fun D => D a b = t * D c d)).mpr
    filter_upwards [shrink_mem a,shrink_mem b,shrink_mem c,shrink_mem d] with m ha hb hc hd
    have f : shrink m b - shrink m a = t • (shrink m d - shrink m c) := by
      rw [shrink_sub,shrink_sub,eq,pair_smul,smul_comm]
    filter_upwards [B.segment half ha hb hc hd ht f] with D e
    rw [e,mul_left_comm]
  cap a b ha hb := by
    apply (B.at_scales (P:=fun D => D (pt a) (pt b) ≤ 1)).mpr
    filter_upwards [B.recover half ha hb] with m fit
    exact (fit.and (B.unit_bound l h j ha hb)).mono fun D e => e.1.trans_le e.2

end Diagram
end InsertRows
end
