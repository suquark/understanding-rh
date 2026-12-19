module
public import RH.Prices.Interpolate.LocalLift

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace InsertRows
variable {K S T : Type} [Field K] [Finite T] {F : Filter (Obj K S → ℝ)} [F.NeBot]
  (i : S → T) (f : Bool → T → S) (t : Bool → ℚ)
  (left : ∀ j, Function.LeftInverse (f j) i) (nn : ∀ j, 0 ≤ t j) (one : ∑ j, t j = 1)
include left nn one

/-- Each index prescribes only finite lists on the two sets of sites
and an integer for the requested tolerance. -/
theorem pairs (law : Sheet F id) (cap : ∀ x, ∃ b : ℝ, ∀ᶠ p in F, p x ≤ b) :
    ∃ L : Filter ((Obj K S → ℝ) × (Obj K T → ℝ)), L.NeBot ∧ Tendsto Prod.fst L F ∧
      Sheet L Prod.snd ∧
      (∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in L, |z.2 (Obj.map i x) - z.1 x| ≤ ε) ∧
      (∀ y, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in L, z.2 y ≤ bound f t z.1 y + ε) := by
  let I := Finset (Obj K S) × Finset (Obj K T) × ℕ
  choose H G live sub good sheet joint using fun a : I =>
    near i f t left nn one law cap a.1 a.2.1 (ε:=1/((a.2.2:ℝ)+1)) (by positivity)
  let L := Filter.bind (atTop : Filter I) (fun a =>
    Filter.bind (H a) (fun p => Filter.map (fun q => (p,q)) (G a)))
  have stage (P : (Obj K S → ℝ) × (Obj K T → ℝ) → Prop) :
      (∀ᶠ z in L, P z) ↔ ∀ᶠ a : I in atTop, ∀ᶠ p in H a, ∀ᶠ q in G a, P (p,q) := by
    simp only [L,eventually_bind,eventually_map]
  have all (P : (Obj K T → ℝ) → Prop) (hp : ∀ a, ∀ᶠ q in G a, P q) :
      ∀ᶠ z in L, P z.2 :=
    (stage _).mpr (Eventually.of_forall fun a => Eventually.of_forall fun _ => hp a)
  have tol {ε : ℝ} (he : 0 < ε) : ∀ᶠ a : I in atTop, 1/((a.2.2:ℝ)+1) ≤ ε := by
    obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
    filter_upwards [eventually_ge_atTop ((∅,∅,m):I)] with a ha
    have le : (m:ℝ) ≤ a.2.2 := Nat.cast_le.mpr ha.2.2
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ he).mp hm,mul_le_mul_of_nonneg_left le he.le,he]
  refine ⟨L,?_,?_,?_,?_,?_⟩
  · constructor
    intro e
    have never : ∀ᶠ _ in L, False := by rw [e]; simp
    obtain ⟨a,k⟩ := ((stage _).mp never).exists
    have := live a
    have := good a
    obtain ⟨p,r⟩ := k.exists
    exact r.exists.choose_spec
  · intro s hs
    exact (stage _).mpr (Eventually.of_forall fun a =>
      ((show ∀ᶠ p in F, p ∈ s from hs).filter_mono (sub a)).mono fun _ m =>
        Eventually.of_forall fun _ => m)
  · exact ⟨all _ (fun a => (sheet a).zero),fun x => all _ (fun a => (sheet a).nonneg x),
      fun hx hy => all _ (fun a => (sheet a).mul hx hy),
      fun hx cert => all _ (fun a => (sheet a).tx hx cert)⟩
  · intro x ε he
    apply (stage _).mpr
    filter_upwards [eventually_ge_atTop (({x},∅,0) : I),tol he] with a ha e
    exact (joint a).mono fun _ h => h.mono fun _ b =>
      (b.1 x (ha.1 (Finset.mem_singleton_self x))).trans e
  intro y ε he
  apply (stage _).mpr
  filter_upwards [eventually_ge_atTop ((∅,{y},0) : I),tol he] with a ha e
  exact (joint a).mono fun _ h => h.mono fun _ b =>
    (b.2 y (ha.2.1 (Finset.mem_singleton_self y))).trans (add_le_add_right e _)

end InsertRows
