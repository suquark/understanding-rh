-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Splitting.BinaryInitialStage
import RH.Digits.Splitting.GroupPathLower

/-!
Price the original grid as one family of additive shares. A free choice
of all the front packets leaves just one sum to send to the back.
All the vertices of the old holding already receive the front packets.
-/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror
open PriceDescent.Window Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace UniformDigits.BinaryInitial

variable {Ω : Type*} {G : Filter Ω} {k I X : Type} [Field k]
    [AddCommGroup X] {m n : ℕ}

variable [Finite I] [Nonempty I] [Finite X]

theorem direct_fan {F : Filter (Obj k Plane → ℝ)} (rows : Direct.Table F)
    (V : View Plane I) (U : Finset Plane) (s : Fin (m+1) → Finset Plane) (x : I → X)
    (hx : V.center.HoldsOn (Cell.hull U) x)
    (sub : ∀ i, U ⊆ s i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in F, Direct.valueAt u (V.comap Prod.fst ⊔ fanView s x) -
      Direct.valueAt u V ≤ leafSum X s - (Cell.hull U).width * Real.log (Nat.card X) + ε := by
  let L (i : Fin m) := View.copies (s i.succ) (id : X → X)
  let Y := V.prod (View.pi L)
  let y (w : I × (Fin m → X)) := x w.1 - ∑ a, w.2 a
  have old (i) : Cell.hull U ≤ Cell.hull (s i) :=
    Cell.hull_le.mpr fun _ h => Cell.mem_hull (sub i h)
  have know (i : Fin m) : Y.center.HoldsOn (Cell.hull U) (fun w => w.2 i) := by
    apply View.holdsOn_hull_iff.mpr
    exact fun _ hp => .actual fun _ _ h => h.1.2 i (sub _ hp)
  have get : Y.center.HoldsOn (Cell.hull U) (fun w => x w.1) :=
    hx.pull_center (le_sup_left.trans Y.le_center)
  have hy : Y.center.HoldsOn (Cell.hull U) y :=
    get.map₂ (View.HoldsOn.pi know) (fun t v => t - ∑ a, v a)
  have order : V.comap Prod.fst ⊔ fanView s x ≤ Y ⊔ View.copies (s 0) y := by
    intro p i j h
    refine ⟨h.1.1, ?_⟩
    intro a
    exact Fin.cases h.2 (fun t => h.1.2 t) a
  let d := ε / 2 / (m+1:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have small : (m:ℝ) * d ≤ ε / 2 := by
    have em := div_mul_cancel₀ (ε/2) (by positivity : (m+1:ℝ) ≠ 0)
    change d * ((m:ℝ)+1) = ε / 2 at em
    linarith only [em,hd]
  filter_upwards [Direct.prod rows.toReading V (View.pi L), Direct.batch rows L,
    eventually_all.mpr (fun i : Fin m => Direct.copies_width rows X (s i.succ) hd),
    Direct.reveal_cell rows Y y (Cell.hull U) (s 0) hy (half_pos he),
    Direct.mono rows.toReading order] with u p sum all cost change
  have charges : ∑ i, Direct.valueAt u (L i) ≤
      (∑ i : Fin m, (Cell.hull (s i.succ)).width * Real.log (Nat.card X)) + m*d := by
    have each := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => sub_le_iff_le_add'.mp
      (abs_le.mp (all i)).2)
    simpa only [Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul,L] using each
  rw [sup_eq_right.mpr (old 0)] at cost
  change Direct.valueAt u Y = _ at p
  rw [leafSum, finsum_eq_sum_of_fintype, Fin.sum_univ_succ]
  linarith only [p,sum,charges,cost,change,small]

variable {p : Ω → Obj k Plane → ℝ} {J : Ice G (ZMod 2)}
  {V W : View Plane I} {b : I → Fin n → ZMod 2} {z f e δ : ℝ}

theorem Paid.fan (paid : Paid p J V W b z f e)
    (rows : Direct.Table (G.map p)) (U : Finset Plane)
    (s : Fin (m+1) → Finset Plane) (x : I → X)
    (hv : V.center.HoldsOn (Cell.hull U) x)
    (sub : ∀ i, U ⊆ s i) (h : Chain U s δ) :
    Paid p J (V.comap Prod.fst ⊔ fanView s x) (W.comap Prod.fst ⊔ fanView s x)
      (b ∘ Prod.fst) z f (e + δ * Real.log (Nat.card X)) := by
  have cost : leafSum X s - (Cell.hull U).width * Real.log (Nat.card X) -
      (leafSum X s - ((Cell.hull U).width + δ) * Real.log (Nat.card X)) ≤
        δ * Real.log (Nat.card X) := by
    exact le_of_eq (by ring)
  refine paid.advance _ _ _ cost
    (fun ε he => eventually_map.mp (direct_fan rows V U s x hv sub he)) ?_
  rw [sup_right_comm]
  exact chain_lower J (W ⊔ View.copy tip b) U s x h

end UniformDigits.BinaryInitial
