import RH.Digits.Depth.BinarySquareFans
import RH.Digits.Depth.BinaryDepthSplit
import RH.Digits.Fans.BinaryChoiceWall
import RH.Digits.Holdings.BinaryViewSeed
import Mathlib.FieldTheory.Finite.Basic

/-! The seed gives a single permutation and two packet lists. The
negative list splits the permuted word. Its upper part determines the
word fed to the positive list. Only Y requests the initial mask. -/

namespace UniformDigits.BinaryDepth
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Probes
open BinarySquare BinaryConvex BinaryProfile
open BinaryCompute (Params Rank low high)
open BinaryChoice (bin cell)
open scoped Classical RealInnerProductSpace
noncomputable section
set_option maxRecDepth 4000

variable {E : Type} {n : ℕ} {v : Params} {V : View Plane E}

structure Fans (v : Params) (n : ℕ) (V : View Plane E) where
  seed : E → BinaryCompute.Seed v n
  observed : (BinaryView.seed v n).comap seed ≤ V

theorem gamma_le (B : ℕ) (hb : 16 ≤ B) : gamma B ≤ 1 :=
  (gamma_small B hb).trans (by norm_num)

theorem actual_sq {D : Depth 2 E} (x : E → ZMod 2) : (D.ι x)^2 = D.ι x := by
  rw [← map_pow]
  exact congrArg D.ι (funext fun e => ZMod.pow_card (x e))

namespace Fans

variable (s : Fans v n V)

def Y : Word E n := fun e => (s.seed e).Y
def π : Perm E n := fun e => (s.seed e).π

theorem origin :
    (BinaryInitial.start n (BinaryCompute.controllerHeight v)).comap
      (fun e => (s.seed e).core) ≤ V.center :=
  fun _ _ _ a => BinaryView.origin_le v n (s.observed (V.le_center a))

private def control : Control (atBase v.B v.precision_min) V s.π where
  K := Cell.hull (permSites v)
  holds := BinaryInitial.perm_hold.pull_center s.origin
  support := by
    intro P
    let p := atBase v.B v.precision_min
    let H := BinaryCompute.controllerHeight v
    let K := Cell.hull (BinaryInitial.controller H)
    have hs := (Cell.support_hull_le (BinaryInitial.controller H) (P := vec P)).mp le_rfl
    have bound := hs.2
    simp only [BinaryInitial.controller, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      plane_inner,vec] at bound
    change _ ∧ -3*H*P.1 + 0*P.2 ≤ K.support (vec P) ∧
      3*H*P.1 + 0*P.2 ≤ K.support (vec P) ∧
      0*P.1 + -4*H*P.2 ≤ K.support (vec P) at bound
    change p.support P ≤ K.support (vec P)
    have height : p.E ≤ H := BinaryCompute.height_le v
    rw [Profile.support]
    refine le_trans (mul_le_mul_of_nonneg_right height
      (le_max_of_le_left (mul_nonneg (by norm_num) (abs_nonneg _)))) ?_
    rw [mul_max_of_nonneg _ _ (show 0 ≤ H by linarith [p.large])]
    refine max_le ?_ (by linarith only [bound.2.2.2])
    rcases le_total 0 P.1 with hP|hP
    · rw [abs_of_nonneg hP]; linarith only [bound.2.2.1]
    · rw [abs_of_nonpos hP]; linarith only [bound.2.1]

/-- Each extra copy is at axis itself. The larger effective cell is
only a bound on scaled depth and does not change any holding site. -/
def packets (b : Bool) : Rows (BinaryChoice.grid v) (bin v) n V where
  cell := BinaryChoice.effective v (BinaryView.given v)
  val j i e := (s.seed e).packet b i j
  supplied j i D hs := by
    have old := hs ((BinaryView.packet v n b j i).pull_center (s.observed.trans V.le_center))
    have cap (a : ℝ) (ha : 0 ≤ a) : (1/10:ℝ)*a ≤ a :=
      mul_le_of_le_one_left ha (by norm_num)
    by_cases drop : BinaryCompute.omitted v j
    · have extra := hs ((BinaryView.omitted_packet v n b j i drop).pull_center
        (s.observed.trans V.le_center))
      refine (old.sup extra).mono ?_
      intro P
      rw [BinaryChoice.effective,ite_eq_left drop,Cell.support_sup,PL.sup_apply,Cell.support_seg,
        Cell.support_seg,real_inner_smul_left,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/10)]
      apply max_le_max (cap _ ((cell v (BinaryView.given v) j).support_nonneg_apply _))
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/10),mul_zero,←mul_assoc]
      norm_num
    · refine old.mono ?_
      intro P
      rw [BinaryChoice.effective,ite_eq_right drop]
      exact cap _ ((cell v (BinaryView.given v) j).support_nonneg_apply _)
  walls := BinaryChoice.depth_wall v _

variable [Nonempty E]

def batch : Batch 2 E := singleBand s.Y (xProfile v.B v.precision_min)
abbrev model : Depth 2 E := paperDepth V s.batch

theorem supports : s.model.Supports V := paperDepth.supports V s.batch

private theorem requested (i : Fin n) :
    (depth v.precision_min s.model).read (s.model.ι (fun e => s.Y e i))
      (mask v.B v.precision_min).input := by
  have a := paperDepth.request_band V s.Y
    (show singleBand s.Y (xProfile v.B v.precision_min) ⊆ s.batch from Set.Subset.rfl) i
  exact a.mono fun P => (xProfile_apply v.B v.precision_min P).ge

private theorem top (i : Fin n) :
    (depth v.precision_min s.model).on (s.model.ι (fun e => s.Y e i))
      (fun P => (atBase v.B v.precision_min).core P ∧ (BinaryChoice.grid v).g*P.1 ≤ 2*P.2) five := by
  have hy : V.center.HoldsOn (Cell.hull (ySites v)) (fun e => s.Y e i) :=
    (BinaryInitial.word_hold.pull_center s.origin).map fun y => y i
  refine Rules.restrict (held s.supports hy (gamma_le v.B v.precision_min)) ?_
  intro P h
  have hp : 1 ≤ P.1 := by linarith only [h.1.1,(atBase v.B v.precision_min).eta]
  have lo : (BinaryChoice.grid v).g / 2 ≤ P.2 := by
    linarith only [h.2,le_mul_of_one_le_right (BinaryChoice.grid v).pos.le hp]
  exact le_trans (by linarith only [H₀large v.B v.precision_min] :
    5 ≤ (v.B:ℝ)^5000 * ((BinaryChoice.grid v).g/2))
    ((mul_le_mul_of_nonneg_left lo (H₀pos v.B v.precision_min)).trans (y_high v (vec P)))

/-- Exactly the selected upper cells supply the actual bit u. -/
private theorem upper_eq (i : Fin n) :
    ((s.packets false).raw s.supports i).portion (fun j => ¬¬high v false j) =
      s.model.ι (fun e => (s.seed e).u i) := by
  have f : (fun e => (s.seed e).u i) =
      ∑ j : Rank v, if high v false j then (s.packets false).val j i else 0 := by
    funext e
    rw [BinaryCompute.Seed.u_eq,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by split <;> rfl
  rw [f,map_sum,Raw.portion]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : high v false j
  · simp only [h,not_true_eq_false,not_false_eq_true,ite_true]; rfl
  · simp only [h,not_false_eq_true,not_true_eq_false,ite_false,map_zero]

private theorem edge (b : Bool) (i : Fin n) (t : ℝ) (lo : -(BinaryChoice.grid v).g ≤ t)
    (hi : t ≤ (BinaryChoice.grid v).g) :
    ((s.packets b).raw s.supports i).Edge (fun j => ¬high v b j) t := by
  intro j P hs h
  have hp : 0 < P.1 := by linarith only [hs]
  split
  · have l := BinaryChoice.wall_low v b (BinaryView.given v) (i:=j) (p:=P) h hs ‹_›
    exact l.trans_le (mul_le_mul_of_nonneg_right lo hp.le)
  · have r := BinaryChoice.wall_high v b (BinaryView.given v) (i:=j) (p:=P) h hs (not_not.mp ‹_›)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi hp.le) r

def source : Sources (depth v.precision_min s.model) (atBase v.B v.precision_min) (Fin n) where
  M := mask v.B v.precision_min
  G := BinaryChoice.grid v
  K := (v.B:ℝ)^20
  m := movement s.control s.supports (gamma_le v.B v.precision_min)
  n := movement s.control.reverse s.supports (gamma_le v.B v.precision_min)
  undo := undo s.model s.π
  Y i := s.model.ι (fun e => s.Y e i)
  A := (s.packets false).raw s.supports
  V := (s.packets true).raw s.supports
  aL _ j := ¬high v false j
  vR _ := high v true
  masked := s.requested
  split := by
    intro i
    change act s.model s.π (fun j => s.model.ι (fun e => s.Y e j)) i = _
    rw [Rows.raw_eq,act_actual s.model s.π s.Y]
    exact congrArg s.model.ι (funext fun e => ((s.seed e).packet_sum false i).symm)
  positive := by
    intro i
    change _ = _ + act s.model (inv s.π) _ i
    simp_rw [Rows.raw_eq,s.upper_eq]
    rw [act_actual s.model (inv s.π) (fun e => (s.seed e).u),← map_add]
    exact congrArg s.model.ι (funext fun e => (s.seed e).packet_sum true i)
  word := fun i => actual_sq (D:=s.model) (fun e => s.Y e i)
  top := s.top
  aEdge := s.edge false
  vEdge i := s.edge true i _
    ((neg_nonpos.mpr (BinaryChoice.grid v).pos.le).trans (half_pos (BinaryChoice.grid v).pos).le)
    (half_le_self (BinaryChoice.grid v).pos.le)

theorem target (pos : s.source.Positive) (neg : s.source.Negative) (i : Fin n) :
    (s.source.build pos neg).b i =
      s.model.ι (fun e => permuted s.π s.Y e i) :=
  act_actual s.model s.π s.Y i

end Fans

end
end UniformDigits.BinaryDepth
