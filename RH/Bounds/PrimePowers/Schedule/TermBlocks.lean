-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Transfer.RampTagsBase
import RH.Bounds.PrimePowers.Sensors.RampTicketTag
import RH.Primes.Bands.BinaryIntervalsLarge
import RH.Bounds.PrimePowers.Schedule.BinaryUpperFees
import RH.Bounds.PrimePowers.Schedule.BinaryExchangeThreshold

/-! Short and long windows use their own sample counts. At one prime
the same primary path serves both sets of requests, with the original
short sensors available for the order-one reads. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Primes
open Real NumberField Disk.Binary Disk.Binary.Sensor
open BinaryUpper (batch)
open scoped Classical

namespace RampGeo
open RampTicket
open RampBand (seed)
open Gain (TagRequest)
variable {J t n H : ℕ} {outer core B : Band} {ρ : ℝ}
    {L : Type} {V : View Plane L} {S : Sensors (𝓞 ℚ) L}
    {y : Fin n → L → 𝓞 ℚ}

private theorem first_margin (sz : BinaryExchange.Bounds J t extra) :
    (↑(m J t + extra:ℕ):ℝ)*log 2 + (16*log (m J t)+1) ≤
      (m J t:ℝ)*log 2 + 32*log (m J t) := by
  have h₂ : log 2 ≤ 5/6 := by
    rw [show (2:ℝ) = 4/3*(3/2) by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [log_le_sub_one_of_pos (show 0 < (4:ℝ)/3 by norm_num),
      log_le_sub_one_of_pos (show 0 < (3:ℝ)/2 by norm_num)]
  rw [Nat.cast_add]
  linarith only [sz.log_large,sz.height,mul_le_mul_of_nonneg_left h₂
    (Nat.cast_nonneg (α:=ℝ) extra)]

/-- A left request keeps its own node index. The right requests have
a different number of nodes. -/
def indices {ι κ : Type} (l r : ℕ) : ι ⊕ κ → Type :=
  Sum.elim (fun _ => Fin (l+1)) (fun _ => Fin (r+1))

def sumTicket {ι κ : Type} {l r : ℕ}
    (f : ι → Fin (l+1) → TagRequest) (g : κ → Fin (r+1) → TagRequest) :
    ∀ i : ι ⊕ κ, indices l r i → TagRequest :=
  fun i => match i with
    | .inl j => f j
    | .inr j => g j

private theorem path_for (src : BinaryExchange.Supply (m J t) core V S y ρ)
    (a : ℚ) (ha : 0 < a) (v : FinPlace ℚ) :
    ∃ (Y : Type) (U : Bose v.whole L Y) (e : _ → Y),
      ((S.map v.toWhole).bose V).Path U e a ∧
      (m J t < v.resPrime.val → ∀ j, BinaryExchange.Primary (m J t) core (y j) ρ v U) := by
  by_cases active : m J t < v.resPrime.val
  · obtain ⟨Y,U,e,path,all⟩ := src.2 S S.has v active a ha
    exact ⟨Y,U,e,path,fun _ => all⟩
  let C := (S.map v.toWhole).bose V
  exact ⟨_,C,id,.refl C (show 0 ≤ (a:ℝ) by exact_mod_cast ha.le),fun h => (active h).elim⟩

/-- At a short row the right endpoint of the original failed gap
gave one list valid throughout. Only its centre is required. -/
private def shortMesh (a : Piece B) :
    Gain.Bend.Mesh 0 (lo a) (hi a) 4 where
  node _ := center a
  low _ := by
    unfold lo
    linarith only [mul_pos (center_pos a) (beta_pos a)]
  upper _ := le_rfl
  distinct i h := (h (by apply Fin.ext;omega)).elim
  last := by
    unfold hi
    linarith only [mul_pos (center_pos a) (beta_pos a)]
  fill := by
    rintro x ⟨p,q⟩
    have top : center a ≤ hi a := by
      unfold hi
      linarith only [mul_pos (center_pos a) (beta_pos a)]
    refine ⟨0,?_⟩
    rw [abs_le]
    constructor <;> linarith only [p,q,top,span_le a,half_le_lo a,center_pos a]
  right := by
    rintro x ⟨p,q⟩
    have hx := (center_pos a).trans_le p
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (center_pos a) p)),
      ← log_div hx.ne' (center_pos a).ne']
    have le : x / center a ≤ 1 + β a := by
      rw [div_le_iff₀ (center_pos a),mul_comm]
      exact q
    exact (log_le_sub_one_of_pos (div_pos hx (center_pos a))).trans (by linarith only [le,beta_le a])

private theorem short_peak (a : Piece B) : (first a).f (center a) = (first a).g (center a) := by
  rw [first,Tent.f_near,Tent.g_near,sub_self,mul_zero,add_zero,sub_zero]

theorem paired (initial : Initial J t outer core B) (hj : 100000 ≤ J)
    (sz : BinaryExchange.Bounds J t extra)
    (src : BinaryExchange.Supply (m J t) core V S y ρ) (step : Step J t core B H)
    (radius : ρ ≤ Real.log (RampTicket.readRatio B)) :
    let w := m J t+extra
    let h := (w:ℝ)*log 2
    let A := batch y (first (B:=B))
    let C := stage J t y src.1 w H
    ∃ (l r : ℕ) (D : Finset Nat.Primes)
      (P : ∀ j : A.I, Grid l (lo j.1) (hi j.1))
      (Q : Grid r (cut w H) (factor J t ρ * seed H)),
      (∀ j, (A.tent j).f ((P j).mesh.node (Fin.last _)) =
        (A.tent j).g ((P j).mesh.node (Fin.last _))) ∧
      (∀ j, (C.tent j).f (Q.mesh.node (Fin.last _)) =
        (C.tent j).g (Q.mesh.node (Fin.last _))) ∧
      (∀ j, (P j).Certified D (h + (16*log (m J t)+1))) ∧
      Q.Certified D (h+32) ∧
      (∀ a : ℚ, 0 < a → ∀ v : FinPlace ℚ, v.resPrime ∈ D →
        RampTags.Requests V S v A.z (fun j => (P j).ticket (A.tent j) v.resPrime) a) ∧
      (∀ a : ℚ, 0 < a → ∀ v : FinPlace ℚ, v.resPrime ∈ D →
        RampTags.Requests V (S ++ A) v (A ++ C).z
          (sumTicket (fun j => (P j).ticket (A.tent j) v.resPrime)
            (fun j => Q.ticket (C.tent j) v.resPrime)) a) := by
  intro w h A C
  choose names same mass using initial.fixed
  let l := 0
  let P (a : Piece B) : Grid l (lo a) (hi a) :=
    { ρ := 4, δ := lo a / 4, positive := by norm_num,
      margin := div_pos (first_window initial a).pos (by norm_num)
      mesh := shortMesh a
      selected := fun _ => names a
      order := fun _ _ => m J t }
  let Q := step.table src.1
  let D := (Gain.primeKeys fun ak : Piece B × Fin (l+1) => (P ak.1).selected ak.2) ∪
    Gain.primeKeys Q.selected
  have short (v : FinPlace ℚ) {Y : Type} (U : Bose v.whole L Y)
      (primary : m J t < v.resPrime.val →
        ∀ j, BinaryExchange.Primary (m J t) core (y j) ρ v U)
      (i : Piece B) (j : Fin n) (k : Fin (l+1)) :
      let r := (P i).ticket (first i) v.resPrime k
      r.order ≤ v.resPrime.val ∧
        ∃ f, U.Tag v.resPrime.val r.order (Signal.C (v.toWhole ∘ y j)) f ∧ r.condition f := by
    dsimp only [Grid.ticket]
    by_cases hit : v.resPrime ∈ (P i).selected k
    · rw [ite_eq_left hit]
      have hh := (first_window initial i).pos
      have large := initial.large hj sz.pos hh
        ((first_window initial i).lt.le.trans (initial.range i).2) v.resPrime
        (same i _ ⟨le_rfl,(first_window initial i).lt.le⟩ hit)
      obtain ⟨f,tag,read⟩ := primary large j
      refine ⟨large.le,f,tag,?_⟩
      intro _ W hW _
      have hx := hh.trans_le hW.1
      have use := core.mem_primes.mp (same i _ hW hit)
      apply le_trans _ (read _ hx use W hx (by rw [sub_self,abs_zero];exact src.1.le))
      change (first i).W (W 0) + lo i / 4 ≤ _
      linarith only [first_top i (W 0),hW.1]
    rw [ite_eq_right hit]
    exact ⟨Nat.zero_le _,0,.read (by rw [← Pair.pl_zero]; exact .tap (.center _)),fun k => (hit k).elim⟩
  refine ⟨l,_,D,fun j => P j.1,Q,fun j => short_peak j.1,fun _ => step.crossing src.1,?_,?_,?_,?_⟩
  · intro j
    refine ⟨fun k => ?_,fun p k hp => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(j.1,k),Finset.mem_univ _,hp⟩)⟩
    have fee := (first_margin sz).trans (mass j.1)
    rw [Finset.mul_sum] at fee
    exact fee
  · have cert := step.certified src.1
    exact ⟨cert.1,fun p k hp => Finset.mem_union_right _ (cert.2 p k hp)⟩
  · intro a ha v _
    obtain ⟨Y,U,e,path,all⟩ := path_for src a ha v
    refine ⟨Y,U,e,path,?_⟩
    rintro ⟨⟨i,j⟩,k⟩
    exact short v U all i j k
  intro a ha v _
  obtain ⟨Y,U,e,path,all⟩ := path_for (src.append A) a ha v
  have past (j : Fin n) (i : Piece B) : (S ++ A).Has (y j) (first i) :=
    (show A.Has (y j) (first i) from ⟨(i,j),rfl,rfl⟩).inr _
  refine ⟨Y,U,e,path,?_⟩
  rintro ⟨(⟨i,j⟩|j),k⟩
  · exact short v U all i j k
  exact step.ticket src.1 radius (past j) path.embeds (fun active => all active j) k

end RampGeo
end
