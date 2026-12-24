module
public import RH.Prices.Interpolate.VariableIssue

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch
open ShortFit Filter
open scoped Classical Pointwise
namespace InsertRows.FixedPower
variable {K S T : Type} [Field K] [Finite T]
  {F : Filter (Obj K S → ℝ)}
  (i : S → T) (f : Bool → T → S) (t : Bool → ℝ)
  (left : ∀ j, Function.LeftInverse (f j) i)
  (nn : ∀ j, 0 ≤ t j) (unit : ∑ j, t j = 1)
include left nn unit

/-- Keep the full old filter as first projection. The second projection is a
draft, with errors tending to zero. No affine elimination has been used yet. -/
theorem lift_one (law : Sheet F id) (U : Obj K S → ℚ) (nu : ∀ x, 0 ≤ U x)
    (up : ∀ x, ∀ᶠ p in F, p x + 1 ≤ (U x:ℝ))
    {z : Obj K S} (hz : z ≠ 0) :
    ∃ L : Filter ((Obj K S → ℝ) × (Obj K T → ℝ)), L.map Prod.fst = F ∧
      Tendsto Prod.snd L (wide f U).draft ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ w in L, w.1 z ≤ w.2 (Obj.map i z) + ε) ∧
      (∀ y, ∀ ε : ℝ, 0 < ε → ∀ᶠ w in L, w.2 y ≤ boundReal f t w.1 y + ε) := by
  let r := wide f U
  let A := (Obj K S → ℝ) × (Obj K T → ℝ)
  let G : Filter A :=
    Filter.bind (atTop : Filter r.Packet) fun s =>
      Filter.bind F fun p =>
        principal {w | ∃ a, Good f t i hz r s p a ∧ w = (p,read s.2.2 a)}
  have stage (P : A → Prop) :
      (∀ᶠ w in G, P w) ↔ ∀ᶠ s : r.Packet in atTop, ∀ᶠ p in F,
        ∀ a, Good f t i hz r s p a → P (p,read s.2.2 a) := by
    simp only [G,eventually_bind,eventually_principal,Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.mono fun _ k => k.mono fun _ m a ha => m _ ⟨a,ha,rfl⟩
    · exact fun h => h.mono fun _ k => k.mono fun _ m _ ⟨a,ha,e⟩ => e.symm ▸ m a ha
  have old : G.map Prod.fst = F := by
    apply le_antisymm
    · intro u hu
      apply (stage _).mpr
      exact Eventually.of_forall fun _ => (show ∀ᶠ p in F, p ∈ u from hu).mono fun _ h _ _ => h
    intro u hu
    obtain ⟨s,test⟩ := ((stage (fun w => w.1 ∈ u)).mp hu).exists
    filter_upwards [test,packet f t i hz left nn unit law U nu up s] with p h a
    obtain ⟨a,ha⟩ := a
    exact h a ha
  have sub : Tendsto Prod.snd G r.draft := by
    intro u hu
    apply (stage _).mpr
    exact (r.stages.mp hu).mono fun _ h => Eventually.of_forall fun _ a ⟨⟨b,m⟩,_⟩ => h b a m
  have low {d : ℝ} (hd : 0 < d) : ∀ᶠ w in G, w.1 z ≤ w.2 (Obj.map i z) + d := by
    let C := Menu.map i (single z hz)
    have nz : Obj.map i z ≠ 0 := by simpa using hz
    apply (stage _).mpr
    filter_upwards [eventually_ge_atTop ((({C},∅),∅,⌈2/d⌉₊) : r.Packet)] with s g
    apply Eventually.of_forall
    intro p a h
    have le := h.2.1 (g.1.1 (Finset.mem_singleton_self C))
    rw [Menu.map_single] at le
    change p z ≤ read s.2.2 a (Obj.map i z) + d
    rw [amount nz, ← sub_le_iff_le_add, le_div_iff₀ (by positivity),
      mul_comm (_-d),mul_sub]
    linarith only [le, Book.precision hd g.2.2]
  have high (y) {d : ℝ} (hd : 0 < d) : ∀ᶠ w in G, w.2 y ≤ boundReal f t w.1 y + d := by
    apply (stage _).mpr
    by_cases hy : y = 0
    · subst y
      apply Eventually.of_forall
      intro _
      filter_upwards [law.zero] with p h
      intro a _
      change p 0 = 0 at h
      simp [ShortFit.read,boundReal,h,hd.le]
    let Y := single y hy
    filter_upwards [eventually_ge_atTop ((({Y},∅),∅,⌈2/d⌉₊) : r.Packet)] with s g
    apply Eventually.of_forall
    intro p a h
    have le := h.2.2 y hy (g.1.1 (Finset.mem_singleton_self Y))
    change read s.2.2 a y ≤ boundReal f t p y + d
    rw [amount hy,div_le_iff₀ (by positivity),mul_comm (_+d),mul_add]
    exact le.trans (add_le_add_right (Book.precision hd g.2.2) _)
  exact ⟨G,old,sub,fun _ => low,fun y _ => high y⟩

end InsertRows.FixedPower
end
