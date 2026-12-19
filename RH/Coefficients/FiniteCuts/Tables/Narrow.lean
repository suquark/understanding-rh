module
public import RH.Coefficients.FiniteCuts.Tables.Centers
public import RH.Bounds.PrimePowers.Readout.LanePaths

/-! From local finite proofs to the original Plan interface. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

open Primes Activation
variable {R L X : Type} [CommRing R] {T : Catalogue R L X}
    {B : Band} {a : ℕ} {ρ : ℝ} {f : L → R}

def Planar.job (T : Catalogue R L X) (ℓ ρ : ℝ) : Planar.Test R L X where
  T := T
  K := stripAt T.p ρ ℓ
  pos _ ht := lt_of_lt_of_le (Real.exp_pos _) ht.1

def target : Set Plane := {z | z 0 = 1 ∧ z ∈ wedge}

theorem Planar.certify {ℓ : ℝ} (hρ : 0 < ρ)
    (h : (job T ℓ ρ).atLevel a f targetᶜ) :
    Secured T T.p a f coord (stripAt T.p ρ ℓ) := by
  obtain ⟨A,h,k⟩ := h
  apply Stable.inWedge h (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith))
  intro t ht z hz eq hw
  have ht' := (job T ℓ ρ).pos t ht
  apply k t ht z hz
  refine ⟨by simp [eq,ht'.ne'],?_⟩
  obtain ⟨l,u⟩ := hw
  constructor
  · change 1.9 * (t⁻¹ * z 0) ≤ t⁻¹ * z 1
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left l (inv_pos.mpr ht').le
  · change t⁻¹ * z 1 ≤ 3.1 * (t⁻¹ * z 0)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left u (inv_pos.mpr ht').le

def Local (T : Catalogue R L X) (B : Band) (ρ : ℝ) (a : ℕ) (f : L → R) :=
  ∀ ℓ ∈ B.carrier, (Planar.job T ℓ ρ).atLevel a f targetᶜ

theorem Local.cover (h : Local T B ρ a f) (hp : 0 < T.p) (hρ : 0 < ρ) :
    Secured T T.p a f coord (near B T.p ρ) := by
  have partial' (U : Finset ℝ) (sub : ∀ ℓ ∈ U, ℓ ∈ B.carrier) :
      Secured T T.p a f coord (⋃ ℓ ∈ U, stripAt T.p ρ ℓ) := by
    induction U using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      refine ⟨1,one_pos,fun r => Can.base ?_⟩
      refine ⟨Pair.pl 0,?_,fun _ h => h.elim⟩
      rw [Signal.rename_C]
      exact .read (.tap (Taps.center _))
    | @insert i J _ ih =>
      have step := Planar.certify hρ (h i (sub i (Finset.mem_insert_self _ _)))
      have more := ih fun x hx => sub x (Finset.mem_insert_of_mem hx)
      apply (step.merge more).restrict
      intro z hz
      obtain ⟨y,hy,hzy⟩ := Set.mem_iUnion₂.mp hz
      rcases Finset.mem_insert.mp hy with rfl|hh
      · exact .inl hzy
      · exact .inr (Set.mem_biUnion hh hzy)
  obtain ⟨U,sub,ok⟩ := centers B (Nat.cast_pos.mpr hp) hρ
  apply (partial' U sub).restrict
  intro t ht
  obtain ⟨ℓ,hℓ,hh⟩ := ok t ht
  exact Set.mem_biUnion hℓ hh

variable {n : ℕ} {A : Type} {S : Sensors A L}
    {V : View Plane L} {ϕ : A → R} {D : Set Plane} {ys : Fin n → L → R}

theorem finite_plan (hp : 0 < T.p) (hρ : 0 < ρ)
    (h : ∀ i, Local T B ρ a (ys i))
    (part : ∀ w ∈ D, w 0 ∈ near B T.p ρ)
    (initial : ∀ {M Y : Type} [Finite M] (c : M → L) (U : Bose R M Y),
      V.comap c ≤ U.label.center →
      (∀ j : S.I, U.Tag T.p 1 (Signal.C (ϕ ∘ S.z j ∘ c))
        ((S.tent j).mask.profile.rescale T.p)) →
      ∀ i, U.Tag T.p (T.tag i) (Signal.C (T.label i ∘ c)) (T.profile i)) :
    Plan V S ϕ T.p a (Plan.narrow D) Plan.aim ys := by
  obtain ⟨d,batch⟩ := Secured.joint fun i => (h i).cover hp hρ
  intro M Y fin c U sub given ε he
  let r : Receiver T := ⟨M,Y,c,U,initial c U sub given⟩
  obtain ⟨Z,W,e,path,available⟩ := batch r ε he
  refine ⟨Z,W,e,path,fun i => ?_⟩
  obtain ⟨g,tag,gap⟩ := available i
  refine ⟨g,tag,?_⟩
  rintro w ⟨hw,ha⟩
  have hs := part w hw
  have ew : coord w = w 0 := by
    apply ite_eq_left
    have ht : 0 < (w 0)⁻¹ := inv_pos.mpr hs.1
    obtain ⟨_,hl,hu⟩ := ha
    constructor
    · exact le_of_mul_le_mul_left (by rw [mul_left_comm]; exact hl) ht
    · exact le_of_mul_le_mul_left (by rw [mul_left_comm (w 0)⁻¹ 3.1]; exact hu) ht
  have e' := gap w (ew.symm ▸ hs)
  rw [ew] at e'
  change 3/4*w 0 ≤ g w
  linarith only [e', show 0 < 1/((d:ℝ)+1) by positivity]


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
