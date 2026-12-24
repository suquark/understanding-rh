import RH.Digits.Depth.BinaryDepthCut
import RH.Digits.Rows.WeightProgram
import RH.Digits.Holdings.WeightTableView

/-!
The product uses the first retained difference. Parity is checked after adding all pairs.
The two discarded residues have strong support on the closed sector,
including both rays. There are two expressions for the retained residue outside the sector.
-/

namespace UniformDigits.BinaryDepth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell View)
open BinaryCompute (Params)
open BinarySquare BinaryProfile
noncomputable section

set_option maxRecDepth 4000
variable {E : Type} {V : View Plane E} {v : Params} {w : E → OneCompute.Input}
  {t : E → OneCompute.Fan} {I J : Bin} {x y : E → ZMod 2}

def leaf (v : Params) (w : E → OneCompute.Input) (t : E → OneCompute.Fan)
    (k : Fin 3) (e : E) : ZMod 2 :=
  Weight.Program.leaf v (w e) (t e) 0 k

theorem sum_leaf (v : Params) (w : E → OneCompute.Input) (t : E → OneCompute.Fan)
    (prod : ∀ e, ((w e).x : ZMod 2) * ((w e).y : ZMod 2) = x e * y e) :
    x*y = leaf v w t 0 + ∑ k : Fin 2, leaf v w t k.succ := by
  funext e
  have a : (∑ k : Fin 3, Weight.Program.leaf v (w e) (t e) 0 k) =
      (w e).x * (w e).y := Weight.Program.leaves v (w e) (t e) 0
  rw [Pi.mul_apply, ← prod e, ← Int.cast_mul, ← a, Int.cast_sum, Fin.sum_univ_succ,
    Pi.add_apply, Finset.sum_apply]
  rfl

namespace Slice
variable {g : BinaryChoice.Geometry (BinaryChoice.layout v)}

open BinaryChoice (division at_origin)
open BinaryChoice.Order (turn twice)

private theorem five_le {P : Point} (hp : (atBase v.B v.precision_min).pair P) :
    5 ≤ OneFan.strength (BinaryChoice.layout v) 0 * ‖BinaryChoice.vec P‖ := by
  have ps := (Profile.pair_range hp).1
  have radius : 1 ≤ ‖BinaryChoice.vec P‖ :=
    (show 1 ≤ P.1 by linarith only [ps]).trans ((le_abs_self _).trans
      ((le_max_left ..).trans (BinaryChoice.radius_le_norm P)))
  have ge : 5 ≤ OneFan.strength (BinaryChoice.layout v) 0 := by
    change (5:ℝ) ≤ (v.B:ℝ)^5000
    have a := BinaryConvex.base_ge v.B v.precision_min
    exact (show (5:ℝ) ≤ v.B by linarith only [a]).trans
      (le_self_pow₀ (by linarith only [a]) (by decide))
  exact ge.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 5).trans ge) radius)

private theorem both {u : E → ℕ} {a : E → ℤ} {z : ℝ}
    (h : division ∅ (g.down 0 z) (g.up 0 z) a u ≤ V) :
    Covered V (fun e => (u e : ZMod 2))
      (fun P => (atBase v.B v.precision_min).pair P ∧ (turn g.forward P).2 ≤ z * P.1) ∧
    Covered V (fun e => ((a e - (u e : ℤ) : ℤ) : ZMod 2))
      (fun P => (atBase v.B v.precision_min).pair P ∧ z * P.1 ≤ (turn g.forward P).2) := by
  obtain ⟨l,r⟩ := BinaryChoice.outputs h (at_origin _)
  refine ⟨⟨_,?_,fun P hP => (five_le hP.1).trans
    (by simpa only [twice] using! Weight.Table.strong_down g (Nat.zero_le 1) z (turn g.forward P) hP.2)⟩,
    ⟨_,r.map (fun n => (n : ZMod 2)),fun P hP => (five_le hP.1).trans
      (by simpa only [twice] using! Weight.Table.strong_up g (Nat.zero_le 1) z (turn g.forward P) hP.2)⟩⟩
  simpa only [OneCompute.cut, Int.cast_natCast] using l.map (fun n => (n : ZMod 2))

private theorem readings (h : Weight.Table.records g w t ≤ V) :
    let a := fun i => (w i).x * (w i).y
    let b := fun i => (OneCompute.picks (t i) 0).left
    let c := fun i => (OneCompute.picks (t i) 0).root
    let L := BinaryChoice.lo g.fan
    let U := BinaryChoice.hi g.fan
    let pair := (atBase v.B v.precision_min).pair
    Covered V (fun i => (b i : ZMod 2)) (fun p => pair p ∧ (turn g.forward p).2 ≤ L*p.1) ∧
    Covered V (leaf v w t 1) (fun p => pair p ∧ L*p.1 ≤ (turn g.forward p).2) ∧
    Covered V (fun i => (c i : ZMod 2)) (fun p => pair p ∧ (turn g.forward p).2 ≤ U*p.1) ∧
    Covered V (fun i => ((a i - (c i:ℤ) : ℤ) : ZMod 2)) (fun p => pair p ∧ U*p.1 ≤ (turn g.forward p).2) := by
  rw [Weight.Table.records,sup_le_iff, Weight.Table.outputs,sup_le_iff,
    Weight.Table.divideOut, Weight.Table.thirds, sup_le_iff, sup_le_iff] at h
  have l := both (g:=g) h.2.1.2
  exact ⟨l.1,l.2,both (g:=g) h.2.1.1⟩

private theorem narrower {x : E → ZMod 2} {S U : Region}
    (h : Covered V x S) (sub : ∀ P, U P → S P) : Covered V x U := by
  obtain ⟨K,hk,hb⟩ := h
  exact ⟨K,hk,fun p hp => hb p (sub p hp)⟩

def ofGeometry {br : Bool} (h : Weight.Table.records g w t ≤ V)
    (pass : (BinaryConvex.grid v.B v.precision_min).pass br I J)
    (region : ∀ p, (BinaryConvex.grid v.B v.precision_min).sector I J p ↔
      BinaryChoice.lo g.fan * p.1 ≤ (turn g.forward p).2 ∧
        (turn g.forward p).2 ≤ BinaryChoice.hi g.fan * p.1)
    (prod : ∀ e, ((w e).x : ZMod 2) * ((w e).y : ZMod 2) = x e * y e) :
    Slice V (BinaryConvex.grid v.B v.precision_min) br I J x y where
  w := leaf v w t 0
  other k := leaf v w t k.succ
  skip no := (no pass).elim
  total _ := sum_leaf v w t prod
  keep _ := by
    intro D γ hγ hs h₁
    obtain ⟨lb,rf,ub,uf⟩ := readings h
    let L := BinaryChoice.lo g.fan
    let U := BinaryChoice.hi g.fan
    let pair := (atBase v.B v.precision_min).pair
    have ord := BinaryChoice.sorted g.fan
    have lt {p : Point} (hp : pair p) : L*p.1 ≤ U*p.1 :=
      mul_le_mul_of_nonneg_right ord (by linarith only [(Profile.pair_range hp).1])
    have line₁ : (rules D hγ).on (D.ι (leaf v w t 0))
        (fun p => pair p ∧ (turn g.forward p).2 ≤ L*p.1) five := by
      have eq : leaf v w t 0 =
          (fun i => ((OneCompute.picks (t i) 0).left : ZMod 2)) -
          (fun i => ((OneCompute.picks (t i) 0).root : ZMod 2)) := by
        funext i
        simp [leaf, Weight.Program.leaf, Weight.triple]
      rw [eq,map_sub]
      exact (rules D hγ).sub (lb.read hs h₁) (Rules.narrow (ub.read hs h₁)
        (fun p hp => ⟨hp.1,hp.2.trans (lt hp.1)⟩))
    have line₂ : (rules D hγ).on (D.ι (leaf v w t 0))
        (fun p => pair p ∧ U*p.1 ≤ (turn g.forward p).2) five := by
      have eq : leaf v w t 0 =
          (fun i => (((w i).x * (w i).y - ((OneCompute.picks (t i) 0).root:ℤ) : ℤ) : ZMod 2)) -
          leaf v w t 1 := by
        funext i
        simp [leaf,Weight.Program.leaf,Weight.Program.value,Weight.triple]
      rw [eq,map_sub]
      exact (rules D hγ).sub (uf.read hs h₁) (Rules.narrow (rf.read hs h₁)
        (fun p hp => ⟨hp.1,(lt hp.1).trans hp.2⟩))
    refine Rules.restrict ((rules D hγ).join line₁ line₂) ?_
    intro P hP
    by_cases side : (turn g.forward P).2 ≤ L * P.1
    · exact le_max_of_le_left (by simp [onRegion,hP.1,side,pair])
    have right : U * P.1 ≤ (turn g.forward P).2 := by
      apply le_of_not_gt
      intro h₂
      apply hP.2
      rw [region]
      exact ⟨le_of_not_ge side,h₂.le⟩
    exact le_max_of_le_right (by simp [onRegion,hP.1,right,pair])
  drop _ k := by
    obtain ⟨_,rf,ub,_⟩ := readings h
    fin_cases k
    · exact narrower rf (fun p hp => ⟨hp.1,((region p).mp hp.2).1⟩)
    · have eq : leaf v w t (Fin.succ (1 : Fin 2)) =
          (fun i => ((OneCompute.picks (t i) 0).root : ZMod 2)) := by
        funext i
        simp [leaf,Weight.Program.leaf,Weight.triple]
      change Covered V (leaf v w t (Fin.succ (1 : Fin 2))) _
      rw [eq]
      exact narrower ub (fun p hp => ⟨hp.1,((region p).mp hp.2).2⟩)

end Slice

end
end UniformDigits.BinaryDepth
