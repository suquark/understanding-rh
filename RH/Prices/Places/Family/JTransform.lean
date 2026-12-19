module
public import RH.Prices.Places.Family.JFamily
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open Certified.Kit.LocalSheet
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {X : I → Plane}
namespace Family
variable (r : Family G v X)
variable {A Y R : Type} [Finite Y] [Finite R]

lemma via_table [Fintype A] {L : Layout I Y} {M : Layout I R} (N : Layout I A)
    {T : Y → K} {U : R → K} (ht : T ≠ 0) (hu : U ≠ 0)
    (f : R × A → Y) (g : R × A → K) (hf : (M.prod N).Local L f)
    (hg : (M.prod N).Pure g) (hi : ∀ q, v (g q) ≤ 1)
    (e : ∀ i, U i = ∑ j, T (f (i,j)) * g (i,j)) :
    ∀ᶠ w in G, r.money M U w ≤ r.money L T w := by
  let := Fintype.ofFinite Y
  have pull := hf.map X
  have pure := hg.map X
  rw [Layout.map_prod] at pull pure
  let Z := ((M.map X).prod (N.map X))
  have p := (pure.pull ((L.map X).local_snd Z)).mul
    (Layout.pure_eq ((L.map X).local_fst Z) (pull.comp ((L.map X).local_snd Z)))
  have k : ∀ᶠ w in G, read (r.val w) Z (fun i => T (f i)*g i) ≤ read (r.val w) (L.map X) T := by
    refine r.laws.contract p ?_ ?_
    · intro ⟨x,y⟩
      by_cases h : x = f y <;> simp [h,hi]
    · intro y; simp [mul_ite]
  have h := r.laws.sum_out (M.map X) (N.map X) (fun i => T (f i)*g i)
  filter_upwards [k,h] with w a b
  have fin : read (r.val w) (M.map X) U ≤ read (r.val w) (L.map X) T := by
    rw [funext e]
    exact b.trans a
  rwa [r.cost _ _ hu,r.cost _ _ ht,WithBot.coe_le_coe] at fin

lemma via [Fintype A] [Nonempty A] (L : Layout I Y) (T : A × Y → K) (hn : T ≠ 0) (x z : I)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, r.money ((atom z A).prod L) T w ≤
      r.money ((atom x A).prod L) T w + fee X x z * log (Nat.card A) + δ := by
  let M := (atom x A).prod L
  have u := r.via_table (L:=M.prod (Layout.wire x z A)) (M:=(atom z A).prod L)
    (atom x A) (Live.prod_ne hn (wires_ne K A)) hn
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..)
    (by simp) (fun _ => by simp [wire])
  filter_upwards [u,r.product M (Layout.wire x z A) hn (wires_ne K A),r.wired x z A hd] with w a b c
  rw [b] at a
  linarith only [a,(abs_le.mp c).2]

end Family
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
