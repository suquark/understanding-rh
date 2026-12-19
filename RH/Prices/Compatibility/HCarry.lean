module
public import RH.Certificates.Unified.RationalColumns
public import RH.Prices.Rules.Movement
import Mathlib.Tactic.Linarith

/-! One equality test for each leg. Its alphabet is just the quotient
seen by that leg. Their cardinalities multiply to the table size. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Setting
open Filter Real
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Type} [Field K]

def natPage (p : Page K) : Page K := fun x => p x * log 2

lemma bits_log (U : Type) : bits U * log 2 = log (Nat.card U) := by
  rw [bits,Real.logb,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

variable {A X : Type} [Finite X]

/-- A move uses just restrictions, products and two-site labels.
The map σ is the identity for ordinary tests and snaps to rational
points for numerical tests. Every column used below is fixed by σ. -/
lemma move_by_edges {Ω : Type*} {G : Filter Ω} (P : Ω → Page K) (σ : Plane → Plane)
    (res : ∀ {x y : Obj K Plane}, Obj.map σ x = x → Obj.map σ y = y →
      x.Res y → ∀ᶠ p in G, P p y ≤ P p x)
    (mul : ∀ {x y : Obj K Plane}, Obj.map σ x = x → Obj.map σ y = y →
      x ≠ 0 → y ≠ 0 → ∀ᶠ p in G, P p (x*y) = P p x + P p y)
    (L : Layout A X) (T : X → K) (live : T ≠ 0) (f g : A → Plane)
    (hf : ∀ i, σ (f i) = f i) (hg : ∀ i, σ (g i) = g i)
    (q ε : ℝ)
    (edge : ∀ i ∈ L.supp, ∀ᶠ p in G,
      P p (Raw.edge K (f i) (g i) (L.Leg i)).obj ≤ q * log (Nat.card (L.Leg i)) + ε) :
    ∀ᶠ p in G, P p (ticket (L.map f) T) ≤ P p (ticket (L.map g) T) +
        (q * log (Nat.card X) + L.finite_supp.toFinset.card * ε) := by
  obtain ⟨x,_⟩ := (Raw.of L T).exists_ne (Raw.obj_ne.mpr live)
  have : Nonempty X := ⟨x⟩
  let s := L.finite_supp.toFinset
  let c (i : s) := L.coord i.val
  have h (i : s) : L.At i (c i) := L.at_coord i
  have k (y z : X) (e : ∀ i, c i y = c i z) : y = z := by
    refine L.separate fun i => ?_
    by_cases hi : i ∈ L.supp
    · exact (L.coord_eq_iff i y z).mp (e ⟨i,L.finite_supp.mem_toFinset.mpr hi⟩)
    exact L.rel_of_notMem hi y z
  let E (i : s) := (Raw.edge K (f i) (g i) (L.Leg i)).obj
  have l := relay_legs T (L.map g) (L.map f) c (fun i => f i) (fun i => g i)
    (fun i => (h i).map g) (fun i => (h i).map f) k
  have nz : (Raw.of (L.map g) T).obj ≠ 0 := Raw.obj_ne.mpr live
  have hn (i) (_ : i ∈ (Finset.univ : Finset ↥s)) : E i ≠ 0 := Raw.edge_ne K _ _ _
  have stable (u : A → Plane) (hu : ∀ i, σ (u i) = u i) :
      Obj.map σ (ticket (L.map u) T) = ticket (L.map u) T := by
    have e : ticket (L.map u) T = Obj.map u (Raw.of L T).obj := by rw [← Raw.map_obj]
    rw [e,Obj.map_map,show σ ∘ u = u by funext i; exact hu i]
  have ge : ∀ i, Obj.map σ (E i) = E i := by
    intro i
    unfold E
    rw [← Raw.map_obj,Raw.map_edge,hf,hg]
  have st (r : Finset ↥s) : Obj.map σ (∏ i ∈ r, E i) = ∏ i ∈ r, E i := by
    rw [map_prod]
    simp only [ge]
  have pr (r : Finset ↥s) : ∀ᶠ p in G, P p (∏ i ∈ r, E i) = ∑ i ∈ r, P p (E i) := by
    induction r using Finset.induction_on with
    | empty =>
      filter_upwards [mul (map_one _) (map_one _) one_ne_zero one_ne_zero] with p h₁
      simp only [one_mul] at h₁
      rw [Finset.prod_empty,Finset.sum_empty]
      linarith
    | @insert i r hi ih =>
      have ne : ∏ j ∈ r, E j ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => hn j (Finset.mem_univ _))
      filter_upwards [mul (ge i) (st r) (hn i (Finset.mem_univ _)) ne,ih] with p h₁ h₂
      rw [Finset.prod_insert hi,h₁,h₂,Finset.sum_insert hi]
  have src : Obj.map σ (ticket (L.map g) T * ∏ i, E i) =
      ticket (L.map g) T * ∏ i, E i := by rw [map_mul,stable _ hg,st]
  filter_upwards [res src (stable _ hf) l,
    mul (stable _ hg) (st Finset.univ) nz (Finset.prod_ne_zero_iff.mpr hn),
    pr Finset.univ,eventually_all.mpr (fun i : s => edge i (L.finite_supp.mem_toFinset.mp i.prop))]
      with p le mu eq ed
  rw [mu,eq] at le
  refine le.trans (add_le_add le_rfl ?_)
  rw [← L.sum_log_card_leg,Finset.mul_sum,← Finset.sum_attach s, Finset.attach_eq_univ]
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ed i)
  simpa only [E, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul,s] using e

end Certified.RationalRead.LocalBound.FiniteDemand
end
