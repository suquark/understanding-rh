module
public import RH.Bounds.PrimePowers.High.SectorTables
public import RH.Prices.Places.Slopes.OffsetBlock
public import RH.Prices.Places.Sensors.SectorThermal
public import RH.Bounds.PrimePowers.High.Once
public import RH.Bounds.PrimePowers.Sensors.Fresh
import all RH.Bounds.PrimePowers.Sensors.Fresh
import all RH.Bounds.PrimePowers.Gain.Slices
import RH.Bounds.PrimePowers.High.Install

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField Primes
open Certified.RationalRead.LocalBound.FiniteDemand ExactPrice.Offset
open scoped Classical 
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    {q : ℕ} {P : ScaleParams} {s : Scale q P}
    {n : ℕ} (z : Fin n → L → 𝓞 ℚ)

private theorem plan_suffix {h fee : ℝ} {old new : Hist}
    (run : Plan s h new old fee) : List.IsSuffix old new := by
  induction run with
  | nil => exact ⟨[],rfl⟩
  | @add hist K fit block => exact ⟨[block],rfl⟩
  | raise _ _ prev => exact prev
  | join _ _ above below => exact below.trans above

set_option maxHeartbeats 1800000 in
theorem batch_cost
    {h : ℝ} (hh : 0 ≤ h) (heightCap : h ≤ s.m*(q:ℝ))
    {hist : Hist} {K₀ : ℕ} (fit : Fits (radius P) hist K₀)
    {block : Block} {boost : Band} {gain lo hi : ℝ}
    (sur : Surplus s h hist block boost gain lo hi)
    {A : ℕ} (ha : 0 < A) (hc : P.c = 1 / (2*A))
    {book : History.Book} (good : book.good) (tail : List.IsSuffix (block :: hist) book.hist)
    (hn : 0 < n) (width : ∀ j l, WidthLE (z j l) h)
    (paid : Shared Z i V S (n * budget s))
    {low high : ℚ} (high_eq : (high:ℝ) = (radius P).inner/2)
    (tags : JointWidth s V S z low) :
    ∀ᶠ t : ℝ in atTop, Costs (plus Z)
      (point i V (install (shape (radius P)) z S (block :: hist)) t)
      (point i V (install (shape (radius P)) z S hist) t)
      ((hi * chargeCap q s.m s.b hist.flatten.length K₀ +
        8 * exp (-gain/2) * block.length * (hi/lo)) * n +
        (Gain.residue hist.length:ℝ) - (Gain.residue (block :: hist).length:ℝ)) := by
  let r := radius P
  let U := reserve r h (budget s) hist
  have hU : 0 ≤ U := reserve_nonneg r hh (show 0 ≤ budget s by unfold budget; positivity) hist
  have hU' : U ≤ (chargeCap q s.m s.b hist.flatten.length K₀:ℝ) := by
    unfold chargeCap
    push_cast
    exact reserve_bound r (add_le_add heightCap le_rfl) (by positivity) hist
      fit
  have total : 0 ≤ n * U := mul_nonneg (Nat.cast_nonneg n) hU
  let T := fresh (shape r) z block
  have mem (i : T.I) : block.get i.1 ∈ block := List.mem_iff_get.mpr ⟨_,rfl⟩

  have sub : (block :: hist).flatten ⊆ book.hist.flatten := by
    intro b hb
    obtain ⟨u,hu,hb⟩ := List.mem_flatten.mp hb
    exact List.mem_flatten.mpr ⟨u,tail.subset hu,hb⟩
  have used {b} (hb : b ∈ block) : b ∈ book.hist.flatten :=
    sub (by rw [List.flatten_cons]; exact List.mem_append_left _ hb)
  obtain ⟨tables,certificate⟩ := Gain.collect_tables fun i : Fin block.length =>
    integral_tags (S:=S) (V:=V) (z:=z)
      sur high_eq tags.1 (List.get_mem block i) good (used (List.get_mem block i))
      (fun _ h => sub (by rw [List.flatten_cons]; exact List.mem_append_right _ h))
  let old := install (shape r) z S hist
  have shared (a : ℚ) (ha : 0 < a) (v : FinPlace ℚ) : Tagged V old v T.z
      (fun i => (tables i.1).ticket (T.tent i) v.resPrime) a := by
    by_cases primary : s.m < v.resPrime.val
    · obtain ⟨stock⟩ := on_empty (v:=v) tags primary ha
      obtain ⟨Y,U,e,path,core⟩ := stock.use (shape r) hist (le_refl (a:ℝ))
      exact ⟨Y,U,e,path,fun i =>
        (certificate i.1).2.2 v path.embeds (fun _ => core) i.2⟩
    · let B := (old.map v.toWhole).bose V
      exact ⟨_,B,id,.refl B (show 0 ≤ (a:ℝ) by exact_mod_cast ha.le),fun i =>
        (certificate i.1).2.2 v (.refl B)
          (fun hb => False.elim (primary hb)) i.2⟩
  let peak := min hi (SlopeStep.cap book:ℝ)
  have hp : 0 < peak := lt_min sur.hi_pos (zero_lt_one.trans_le (SlopeStep.cap_pos book))
  have tops (j : T.I) : (block.get j.1).scale ≤ peak :=
    le_min (sur.bounds _ (mem j)).2 (SlopeStep.scale_control good (used (mem j))).1
  have inc := schedule Z i V old (T:=T)
    (d := fun i => (block.get i.1).left r) (u := fun i => (block.get i.1).right r)
    (history_cost Z i V r hh hist width paid) total hh (by linarith [sur.gain_ge]) hp
    (fun i => width i.2)
    (fun i => shape_window r (tops i))
    (fun i => tables i.1) (SlopeStep.pool book s.b) (fun i => (certificate i.1).2.1)
    (book:=book) (fun i => by
      rw [(certificate i.1).1.2.2]
      exact SlopeStep.window r good (used (mem i)) (tops i))
    (H:=s.m*q) (N:=rowCount low high) ha (SlopeStep.enough book s.b)
    (by simpa using heightCap) sur.gain_ge
    (min_le_right _ _)
    (fun i => (certificate i.1).1.2.1)
    (fun i => SlopeStep.cut_le good (used (mem i)) r)
    (fun i => SlopeStep.usable_gap ha hc good (used (mem i)) _)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  let bound := SlopeStep.batchAsk book q s.b s.m A n low high block.length hist.length
  have card : Fintype.card T.I = block.length*n := by
    change Fintype.card (Fin block.length × Fin n) = _
    simp
  have ha : 0 < Gain.allowance hist.length (Gain.steps bound) := by
    unfold Gain.allowance Gain.slice Gain.steps
    positivity
  have allHot := inc hist.length fun v _ => shared _ (by rw [card]; exact ha) v
  filter_upwards [allHot] with t estimate
  refine estimate.mono ?_
  rw [← neg_div]
  have hg : 0 < gain/2 := by linarith only [sur.gain_ge]
  let B := hi * (n * U + 4 * exp (-gain/2) *
    ∑ j : T.I, 1 / (block.get j.1).left r)
  have fee := priced_block (shape r) z r (block:=block) (before:=0) (after:=B / (gain/2))
    total sur.gain_ge hn sur.lo_pos sur.hi_pos (fun b hb => (sur.bounds b hb).1)
    (by rw [sub_zero,mul_div_cancel₀ _ hg.ne'])
  rw [zero_div,zero_add,mul_div_cancel_left₀ _ hn₀.ne'] at fee
  have hfee := (div_le_iff₀ hn₀).mp (fee.trans (add_le_add
    (mul_le_mul_of_nonneg_left hU' sur.hi_pos.le) le_rfl))
  rw [List.length_cons,← Gain.decrease hist.length,add_div,mul_div_cancel_left₀ _ hg.ne']
  have nonneg : 0 ≤ n * U + 4 * exp (-gain/2) *
      ∑ j : T.I, 1 / (block.get j.1).left r :=
    add_nonneg total (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      div_nonneg zero_le_one (Batch.left_pos _ r).le))
  apply le_trans _ ((add_le_add_left hfee (Gain.slice hist.length:ℝ)).trans_eq (by ring))
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) nonneg) hg.le) _

/-- The residue part of each successful comparison cancels exactly
against the one in the next step. -/
theorem finite_plan
    {h : ℝ} (hh : 0 ≤ h) (heightCap : h ≤ s.m*(q:ℝ))
    {hist base : Hist} {cost : ℝ}
    (run : Plan s h hist base cost)
    {A : ℕ} (ha : 0 < A) (hc : P.c = 1 / (2*A))
    {book : History.Book} (good : book.good) (sub : List.IsSuffix hist book.hist)
    (hn : 0 < n) (width : ∀ j l, WidthLE (z j l) h)
    (paid : Shared Z i V S (n * budget s))
    {low high : ℚ} (high_eq : (high:ℝ) = (radius P).inner/2)
    (tags : JointWidth s V S z low) :
    ∀ᶠ t : ℝ in atTop, Costs (plus Z)
      (point i V (install (shape (radius P)) z S hist) t)
      (point i V (install (shape (radius P)) z S base) t)
      (cost * n + (Gain.residue base.length:ℝ) - (Gain.residue hist.length:ℝ)) := by
  induction run with
  | nil hist =>
    simp only [zero_mul,zero_add,sub_self]
    exact Eventually.of_forall (fun _ => Costs.refl _ _)
  | add K₀ fit sur =>
    exact batch_cost Z i V S z hh heightCap fit sur ha hc good sub hn width paid high_eq tags
  | raise _ larger prev =>
    filter_upwards [prev sub] with t h
    exact h.mono (sub_le_sub_right (add_le_add_left
      (mul_le_mul_of_nonneg_right larger (Nat.cast_nonneg n)) _) _)
  | join path _ above below =>
    filter_upwards [above sub,below ((plan_suffix path).trans sub)] with t up down
    exact (up.trans down).mono (le_of_eq (by ring))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
