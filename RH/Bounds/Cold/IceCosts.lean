module
public import RH.Bounds.Cold.IceExact
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct.WindowCost
open Kit Fan Birth NumberField Resonance Primes
variable {K : Type} [Field K] (Z : Kit K) {Ω : Type*} {G : Filter Ω}
  {D E F : Type} [Field D] [Finite E] [Finite F]
  {S T U : State} {a b : ℝ}

def below (J : Ice G D) (V : View Plane E) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ z in (trial Z) ×ˢ G, valueAt z.1 V ≤ J.center V z.2 + δ

def extraCost (J : Ice G D) (V : View Plane E) (a : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ z in (trial Z) ×ˢ G, valueAt z.1 V ≤ J.center V z.2 + a + δ

def changeCost (J : Ice G D) (S T : State) (a : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ z in (trial Z) ×ˢ G, valueAt z.1 T.view - valueAt z.1 S.view ≤
      J.center T.view z.2 - J.center S.view z.2 + a + δ

lemma labels (J : Ice G D) (A : Type) [Finite A] [Nonempty A] (s : Finset Plane) :
    below Z J (View.copies s (id : A → A)) := by
  intro δ pos
  filter_upwards [tendsto_fst.eventually (copies_width (trial_table Z) A s pos),
    tendsto_snd.eventually (J.center_copies_width A s)] with z h e
  rw [e]
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

variable {Z} {J : Ice G D}

lemma noCharge {V : View Plane E} (h : below Z J V) : extraCost Z J V 0 := by
  simpa only [extraCost,below,add_zero] using h

lemma extraCost.mono {V : View Plane E} (h : extraCost Z J V a) (le : a ≤ b) :
    extraCost Z J V b := fun δ pos => (h δ pos).mono fun _ e => e.trans (by gcongr)

lemma extraCost.prod [Nonempty E] [Nonempty F] {V : View Plane E} {W : View Plane F}
    (h : extraCost Z J V a) (k : extraCost Z J W b) : extraCost Z J (V.prod W) (a+b) := by
  intro δ pos
  filter_upwards [tendsto_fst.eventually (Direct.prod (trial_table Z) V W),
    tendsto_snd.eventually (J.center_prod V W),h _ (half_pos pos),k _ (half_pos pos)] with p e f l r
  linarith only [e,f,l,r]

lemma extraCost.follow (h : extraCost Z J S.view a) (k : changeCost Z J S T b) :
    extraCost Z J T.view (a+b) := by
  intro δ pos
  filter_upwards [h _ (half_pos pos),k _ (half_pos pos)] with p l r
  linarith only [l,r]

theorem changeCost.trans (h : changeCost Z J S T a) (k : changeCost Z J T U b) :
    changeCost Z J S U (a+b) := by
  intro δ pos
  filter_upwards [h _ (half_pos pos),k _ (half_pos pos)] with p l r
  linarith only [l,r]

theorem changeCost.mono (h : changeCost Z J S T a) (le : a ≤ b) :
    changeCost Z J S T b := fun δ pos => (h δ pos).mono fun _ e => e.trans (by gcongr)

lemma tensor [Nonempty E] [Nonempty F] {V : View Plane E} {W : View Plane F}
    (h : below Z J V) (k : below Z J W) : below Z J (V.prod W) := by
  simpa only [below,extraCost,add_zero] using (noCharge h).prod (noCharge k)

end Certified.Watch.Direct.WindowCost
end
