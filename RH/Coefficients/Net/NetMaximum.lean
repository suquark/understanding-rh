module
public import RH.Coefficients.Net.NetRules
public import RH.Coefficients.Net.BoardAppend
import Mathlib.Tactic.Linarith
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Paper Envelope Unified Panel Score
variable {Ω : Type*} {G : Filter Ω} {R K L I X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {T : Bose R L I} {S : Finset (Seed T p)}
variable {C : Tables G R K L p}
namespace Board
variable {B : Board C S X} {V : Board C S Y} {W : Board C S Z}
variable {i : X → Y} {j : Y → Z}

variable [Finite X]

theorem append_more (M : Mask) (a : ℝ) (z : Signal R L X)
    (hz : payable C.D C.P C.t B.W.ρ a z) {f : PL}
    (cold : Soft B.low (Signal.rename Sum.inl z) f)
    (gap : ∃ δ : ℝ, 0 < δ ∧ (M.shift (-a)).profile ≤ f - PL.const δ) :
    More B (B.append M a z hz) Sum.inl := by
  have oldhot := ((embeds_addRows _ _).trans (embeds_addTaps _ _ _)).trans
      (B.append_high M a z hz)
  have oldcold := ((embeds_addRows _ _).trans (embeds_addTaps _ _ _)).trans
      (B.append_low M a z hz)
  refine ⟨fun _ => rfl,rfl,?_,?_,M.dummy C.t,?_,?_⟩
  · convert oldhot using 1
    funext x; cases x <;> rfl
  · convert oldcold using 1
    funext x; cases x <;> rfl
  · intro ι _ N x
    rw [ask,ask,B.append_hot]
    exact parallel_lower _ _ _ _ _ _ C.lh
  · rw [B.append_cold]
    have hr : Ready B.low (Signal.rename Sum.inl z) f := by
      simpa only [Signal.rename_id] using cold.strong (Embeds.refl _)
    simpa only [Mask.dummy,Mask.shift_dummyProfile] using hr.free C.lc C.fc _ gap

variable {ι : Type} [Finite ι] [Nonempty ι] {f : ι → PL} {e : ℝ}

omit [Finite X] in
private theorem group_swap (Y : Type) (D : Mask.Label f e) (z : Signal R L X) (j : ι) :
    Signal.rename (swapRight X Y D.M.Y) (D.group (Signal.rename Sum.inl z) j) =
    Signal.rename Sum.inl (D.group z j) := by
  simp only [Mask.Label.group,Mask.Label.part,map_sum,Mask.rename_share,Signal.rename_rename]
  rfl

omit [Finite X] in
theorem append_group (B : Board C S X) (D : Mask.Label f e) (a : ℝ) (z : Signal R L X)
    (hz : payable C.D C.P C.t B.W.ρ a z) (j : ι) :
    let V := B.append D.M a z hz
    payable C.D C.P C.t V.W.ρ a (D.group z j) ∧
    V.high.Read (Signal.rename Sum.inl (D.group z j)) (f j - PL.const (4*e)) ∧
    V.low.Read (Signal.rename Sum.inl (D.group z j)) (f j - PL.const (4*e+a)) := by
  refine ⟨B.W.append_group D a z hz C.hs.ultra j,?_,?_⟩
  · rw [← group_swap]
    exact (B.append_high _ _ _ hz).read (D.read _ _ _)
  · rw [← group_swap]
    exact (B.append_low _ _ _ hz).read (D.read_shift _ _ _ _)

omit [Finite X] in
private theorem glue {A : Bose R L X} {x q r u v : Signal R L X} {f g : PL} {ε δ : ℝ}
    (hd : ε ≤ δ) (eq : q-u = r+v)
    (hq : Soft A (x-q) (f-PL.const ε)) (hr : Soft A (x-r) (g-PL.const ε))
    (hu : A.Read u (f-PL.const δ)) (hv : A.Read v (g-PL.const δ)) :
    Soft A (x-(q-u)) ((f ⊔ g)-PL.const δ) := by
  have left : Soft A (x-(q-u)) (f-PL.const δ) := by
    rw [show x-(q-u) = x-q+u by ring]
    exact (hq.add (.read hu)).mono (le_inf (fun _ => sub_le_sub le_rfl hd) le_rfl)
  have right : Soft A (x-(q-u)) (g-PL.const δ) := by
    rw [eq,← sub_sub]
    exact (hr.sub (.read hv)).mono (le_inf (fun _ => sub_le_sub le_rfl hd) le_rfl)
  refine (left.sup right).mono fun P => ?_
  simp [PL.sup_apply,PL.sub_apply,max_sub_sub_right]

theorem combine_bound {x : Signal R L I} {q r : Signal R L X} {f g : PL} {a ε : ℝ}
    (he : 0 < ε) (hq : B.Bound x q a f (ε/8)) (hr : B.Bound x r a g (ε/8)) :
    ∃ (Y : Type) (_ : Finite Y) (V : Board C S Y) (i : X → Y), More B V i ∧
      ∃ u, V.Bound x u a (f ⊔ g) ε := by
  let d : Bool → PL := fun j => if j then g else f
  obtain ⟨D⟩ := Mask.Label.make d (show 0 < ε/4 by linarith only [he])
  let z := q-r
  have hz : payable C.D C.P C.t B.W.ρ a z := hq.charge.sub C.hs.ultra hr.charge
  have cold := hr.cold.sub hq.cold
  have eq : B.shadow x r - B.shadow x q = Signal.rename Sum.inl z := by
    simp only [shadow,z, map_sub, sub_sub_sub_cancel_left]
  rw [eq] at cold
  let V := B.append D.M a z hz
  have lift : More B V Sum.inl := by
    refine append_more D.M a z hz cold ⟨ε/8, by linarith, fun P => ?_⟩
    have p : finInf d P ≤ f P := finInf_le d false P
    have q : finInf d P ≤ g P := finInf_le d true P
    have l := D.high_shift a P
    simp only [PL.sub_apply,PL.const_apply,PL.inf_apply]
    rw [le_sub_iff_add_le]
    exact le_min (by linarith only [l,q]) (by linarith only [l,p])
  have eq2 : Signal.rename Sum.inl q - D.group z false =
      Signal.rename Sum.inl r + D.group z true := by
    have t := D.sum_group z
    rw [Fintype.sum_bool, show z = q-r from rfl, map_sub] at t
    exact sub_eq_iff_eq_add.mpr (by rw [add_assoc,t,add_sub_cancel])
  have ht := congrArg (Signal.rename (Sum.inl : (X ⊕ D.M.Y) → (X ⊕ D.M.Y) ⊕ S)) eq2
  rw [map_sub,map_add] at ht
  obtain ⟨p0,t0,g0⟩ := B.append_group D a z hz false
  obtain ⟨_,t1,g1⟩ := B.append_group D a z hz true
  rw [show 4*(ε/4) = ε by ring] at t0 g0 t1 g1
  have aa := hq.rename lift
  have bb := hr.rename lift
  refine ⟨_,_,V,_,lift,_,aa.charge.sub C.hs.ultra p0,?_,?_⟩
  · rw [shadow,map_sub]
    exact glue (show ε/8 ≤ ε by linarith) ht aa.hot bb.hot t0 t1
  · rw [shadow,map_sub]
    exact glue (show ε/8+a ≤ ε+a by linarith) ht aa.cold bb.cold g0 g1

end Board
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
