module
public import RH.Bounds.PrimePowers.Sector.SectorLow
public import RH.Bounds.PrimePowers.Sensors.Fresh
import all RH.Bounds.PrimePowers.Sensors.Fresh

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open NumberField Activation Graded
variable (Z : Kit K)
variable {L : Type} [Fintype L]
variable (i : ℚ →+* K) {s : Finset Nat.Primes}
variable (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open Sensors
variable {S T : Sensors (𝓞 ℚ) L}

lemma transfer (h : ∀ j, T.Has (S.z j) (S.tent j)) :
    ∀ u > 0, Costs (plus Z) (point i V S u) (point i V T u) 0 :=
  fun _ hu => point_mono Z i V hu fun j => .inr ⟨_,h j,fun _ => le_max_left ..⟩

lemma sum_shared {U W : ℝ} (hu : Shared Z i V S U) (hw : Shared Z i V T W) :
    Shared Z i V (S ++ T) (U+W) := by
  obtain ⟨h,r,d,hh,hr,hz,hd,hc⟩ := hu
  obtain ⟨t,v,e,ht,hv,hy,he,hw⟩ := hw
  refine ⟨Sum.elim h t,Sum.elim r v,Sum.elim d e,Sum.rec hh ht,Sum.rec hr hv,
    Sum.rec hz hy,Sum.rec hd he,fun B a ha u hu => ?_⟩
  let X := S.lower fun j => a*(h j+r j)
  let Y := T.lower fun j => a*(t j+v j)
  have eq : (S ++ T).lower (fun j => a*(Sum.elim h t j + Sum.elim r v j)) = X ++ Y := by
    have hfun : (fun j => a*(Sum.elim h t j + Sum.elim r v j)) =
        Sum.elim (fun j => a*(h j+r j)) (fun j => a*(t j+v j)) := by
      funext i
      cases i <;> rfl
    exact (congrArg (S ++ T).lower hfun).trans (lower_append S T _ _)
  rw [eq,sum_append]
  simp only [Sum.elim_inl,Sum.elim_inr]
  have h1 : Costs (plus Z) (point i V ((S++T)++B) u) (point i V (S++(T++B)) u) 0 := by
    refine transfer Z i V ?_ u hu
    rintro ((i|i)|i)
    · exact (S.has i).inl _
    · exact ((T.has i).inl B).inr _
    · exact ((B.has i).inr T).inr _
  have h2 : Costs (plus Z) (point i V (X++(T++B)) u) (point i V (T++(X++B)) u) 0 := by
    refine transfer Z i V ?_ u hu
    rintro (i|i|i)
    · exact ((X.has i).inl B).inr _
    · exact (T.has i).inl _
    · exact ((B.has i).inr X).inr _
  have h3 : Costs (plus Z) (point i V (Y++(X++B)) u) (point i V ((X++Y)++B) u) 0 := by
    refine transfer Z i V ?_ u hu
    rintro (i|i|i)
    · exact ((Y.has i).inr X).inl _
    · exact ((X.has i).inl Y).inl _
    · exact (B.has i).inr _
  refine ((((h1.trans (hc (T++B) a ha u hu)).trans h2).trans
    (hw (X++B) a ha u hu)).trans h3).mono ?_
  exact le_of_eq (by ring)

open High
variable {n : ℕ} {z : Fin n → L → 𝓞 ℚ}

private lemma new_shared (r : Radius)
    {h : ℝ} (hh : 0 ≤ h) (hz : ∀ j l, WidthLE (z j l) h) (block : Block) :
    Shared Z i V (fresh (High.shape r) z block) (n * High.added r h block) := by
  let F := fresh (High.shape r) z block
  let d (i : F.I) := (block.get i.1).left r
  have hd (i : F.I) : (F.tent i).ValidCut (d i) := by
    have window := shape_window (b:=block.get i.1) r le_rfl
    exact ⟨window.pos,window.f_neg.le,window.f_lt.le⟩
  have total : n * High.added r h block = ∑ i : F.I, (h+4) / d i := by
    change _ = ∑ i : Fin block.length × Fin n, (h+4) / (block.get i.1).left r
    rw [High.added,Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = ∑ _ : Fin n, (h+4) / (block.get i).left r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [total]
  refine ⟨fun _ => h,fun _ => 0,d,fun _ => hh,fun _ => le_rfl,
    fun i => hz i.2,hd,fun T a ha u hu => ?_⟩
  have H := lower_cost Z i V F T (fun _ => a*(h+0)) d
    (fun _ => by positivity) hd u hu
  apply H.mono
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [add_zero, neg_zero,Real.exp_zero]
  apply le_of_eq
  ring

theorem history_cost (r : Radius)
    {h b : ℝ} {S : Sensors (𝓞 ℚ) L} (hh : 0 ≤ h) (hist : Hist)
    (hz : ∀ j l, WidthLE (z j l) h) (charged : Shared Z i V S (n * b)) :
    Shared Z i V (install (High.shape r) z S hist) (n * reserve r h b hist) := by
  induction hist with
  | nil => exact charged
  | cons block hist ih =>
    rw [reserve,mul_add]
    exact sum_shared Z i V ih (new_shared Z i V r hh hz block)

end Certified.RationalRead.LocalBound.FiniteDemand
end
