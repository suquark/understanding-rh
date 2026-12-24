module
public import RH.Tensor.Regroup.Compiler
public import RH.Tensor.Simulation.RingFront
public import RH.Tensor.Simulation.RingCount
import Mathlib.Tactic.NormNum
public import RH.Tensor.Regroup.Encoding
public import RH.Tensor.Regroup.Recovery

/-! The first rounds give the exact row and charge bounds needed to
encode a tile. The total size of an accepted table is checked against
the same capacity used by the later rounds. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params
open scoped Classical
set_option exponentiation.threshold 5000
variable {s : Scale} {m q : ℕ}

theorem tight_width (large : (window m).threshold m first 100 (sepExp m) ≤ s.T)
    (hq : q ≤ s.T) : ((window m).K+1) * width 100 s q ≤ s.B 114 := by
  have h : (window m).K+4 ≤ s.T := by
    simp only [threshold,max_le_iff] at large
    exact large.2.2.2.2.2.1
  have h₁ : s.T ≤ s.B 1 := by rw [s.B_one]; exact Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul_left _ (width_mono 100 s hq)).trans ?_
  rw [← zero_add ((window m).K.succ * width 100 s s.T)]
  exact width_slack 100 s ((window m).K+1) 0 ((show 0+((window m).K+1) ≤ s.T by omega).trans h₁)

open Switch

theorem Switch.regroup (U : Kit (RingHost.arity s) (axes Unit q)) (c : Code (bus m s q U))
    (cap : ∀ x (u : (bus m s q U).Deal x), (bus m s q U).Accepted u →
        ∑ i, (u.2 i).rows.card ≤ capacity m last s q)
    (hi : capacity m last s q ≤ terminals (first+2) s) :
    Regroup c := by
  refine ⟨Switch.decode c, fun x t ht => ?_⟩
  obtain ⟨r⟩ := RingHost.Bus.Run.exists_run t
  let := Fintype.ofFinite (Sigma r.V)
  have st := Source.of_run ((cap x t ht).trans
    (hi.trans (terminal_mono s (by decide : first+2 ≤ peak+gap/4)))) r
  obtain ⟨w,hw⟩ := st.encode c
  exact ⟨w,hw,fun _ hw' => st.rigid hw' hw⟩

/-- Fix the two stages and the split once, before choosing the input.
Write P for the final terminal budget. The first sum ranges over calls,
and the last over public proposals. Each leaves error at most 2⁻⁽²ᴾ⁺¹⁾.
Regrouping is exact, so the combined error is at most 2⁻²ᴾ. -/
theorem sharp_listing {F : RingHost.Table s} (hf : F.Fast)
    (hm : cutSize ≤ m) (hq : 0 < q) (lt : q < s.T)
    (front : (window m).threshold m first 100 (sepExp m) ≤ s.T)
    (tail : (window m).threshold m last 10000 (sepExp m) ≤ s.T)
    (lo : terminals (first+1) s ≤ capacity m last s q)
    (hi : capacity m last s q ≤ terminals (first+2) s)
    (a : ∀ i<q, early s m i) (b : ∀ i<s.T-q, late s m q i) :
    ∃ A : Soup s, A.Listed ∧ ∀ x, Near (err (2*terminals last s)) (F.val x) (A.val x) := by
  let p := window m
  have sz := p.sizes m first 100 s (sepExp m) rfl front
  obtain ⟨S,small,works⟩ := RingHost.Front.host_slab hf
  obtain ⟨U,well,gate,bundle⟩ := initial S (RingHost.Front.arity_pos s)
    (small.mono (s.B_mono hm) le_rfl) hq sz a
  have cards := RingHost.Front.cards s
  have narrow := well.card.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (tight_width front lt.le))
  have charge : ∀ r d, |U.charge r d| ≤ (2:ℤ)^s.B 200 := by
    intro r d
    apply (well.charge r d).trans
    exact_mod_cast (p.cap_mono 100 s lt.le).trans (sz.final_cap.trans
      (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))))
  have cap : ∀ x (u : (bus m s q U).Deal x), (bus m s q U).Accepted u →
      ∑ i, (u.2 i).rows.card ≤ capacity m last s q := by
    intro x u ha
    have h := (bundle (RingHost.query s x u.1) _ (RingHost.shift_nonpos s u.1.1)
      (RingHost.Front.total s) cards).2
    exact (size_le_volume p.qpos u.2).trans (h u.2 ha).1
  let c := Switch.code (B:=bus m s q U) narrow
  let J := joinOfRegroup U lt.le c charge cap (Switch.regroup U c cap hi)
  have left (x : s.Input) : Near (err (2*terminals last s + 1)) (F.val x) (woven m s q U x) := by
    rw [RingHost.Front.expand works,woven]
    refine Near.sum_budget (n:=2 * ceiling m last s q)
      (k:=RingHost.arity s * (s.N*s.L)) ?_
      (Finset.card_univ.le.trans (RingHost.Front.count x)) ?_
    · exact fun u _ => (bundle (RingHost.query s x u) _ (RingHost.shift_nonpos s u.1)
        (RingHost.Front.total s) cards).1
    · have first_cap := (terminal_mono s (Nat.le_succ first)).trans lo
      have last_cap := (terminal_mono s (by decide : last ≤ first)).trans first_cap
      have hc := (RingHost.Front.cost s).trans first_cap
      have pos : 0 < terminals last s := Nat.mul_pos s.N_pos (s.B_pos _)
      rw [ceiling]
      omega
  obtain ⟨V,g,one,ok,records,weight,check⟩ :=
    back (p.sizes m last 10000 s (sepExp m) rfl tail) ((by decide : 10^950 ≤ cutSize).trans hm)
      lt gate b J.A J.tag J.marked J.labels J.size J.cold J.records J.weight
  have all (x) (e) := check (J.j e) (J.P x e) (J.count e) (J.displays x e) (J.cap x e)
  obtain ⟨A,list,readout⟩ := J.compile V g one ok records weight (fun e => (all (fun _ => false) e).2)
  refine ⟨A,list,fun x => ?_⟩
  have pos : 0 < terminals last s := Nat.mul_pos s.N_pos (s.B_pos _)
  have right : Near (err (2*terminals last s + 1)) (woven m s q U x) (A.val x) := by
    rw [J.regroup,readout]
    exact Near.sum_budget (n:=2*(2*terminals last s)) (k:=terminals last s)
      (fun e _ => (all x e).1) (Finset.card_univ.le.trans J.exterior) (by omega)
  exact (left x).trans_budget right (by omega) (by omega)

/-- The addresses are fixed by F before the exterior input is supplied.
There is no diagonal choice in this estimate. -/
theorem uniform_listing {F : RingHost.Table s} (hf : F.Fast)
    (hm : cutSize ≤ m) (hq : 0 < q) (lt : q < s.T)
    (front : (window m).threshold m first 100 (sepExp m) ≤ s.T)
    (tail : (window m).threshold m last 10000 (sepExp m) ≤ s.T)
    (lo : terminals (first+1) s ≤ capacity m last s q)
    (hi : capacity m last s q ≤ terminals (first+2) s)
    (a : ∀ i<q, early s m i) (b : ∀ i<s.T-q, late s m q i) :
    ∃ u : s.Input, ∀ x, Near (err (2*terminals last s)) (F.val x) (RingHost.reading u x) := by
  obtain ⟨B,hB,g⟩ := sharp_listing hf hm hq lt front tail lo hi a b
  obtain ⟨u,readout⟩ := RingHost.public_input B hB
  exact ⟨u,fun x => by rw [readout]; exact g x⟩

theorem impossible_at_switch (step start : ℕ) (hp : 0<step) (hm : cutSize ≤ m) :
    let s := trialScale m step start
    ∃ q, 0<q ∧ q<s.T ∧ ¬ tests m step start q s := by
  intro s
  obtain ⟨q,hq,lt,lo,hi,h⟩ := both m step start hp (levels.2.2.1.trans hm)
  refine ⟨q,hq,lt,?_⟩
  intro pass
  obtain ⟨early,late⟩ := h pass
  let p := window m
  let e := sepExp m
  have sizes : max (p.threshold m first 100 e) (p.threshold m last 10000 e) ≤ s.T :=
    (le_max_right _ _).trans (le_max_left (baseRounds m) _)
  obtain ⟨left,right⟩ := max_le_iff.mp sizes
  obtain ⟨F,hF,diag⟩ := RingHost.assemble_gates s
  obtain ⟨u,g⟩ := uniform_listing hF hm hq lt left right lo hi early late
  have pos : 0 < terminals last s := Nat.mul_pos s.N_pos (s.B_pos _)
  have quarter : Near (err 2) (F.val u) (RingHost.reading u u) := (g u).relax (by omega)
  have := quarter.diag (diag u)
  norm_num [err] at this

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square

private theorem positive_denom (n : ℕ) : 0 < branchDenom n := Nat.succ_pos _

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end

/-! The old and new tables are in bijection on all accepted inputs.
Both numerical estimates use the same round with different marker
budgets. At the switch the values agree exactly. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square

theorem failures :
    Failures (branchDenom (4*Separator.cutCap (12*2^(cutSize+1)))) (needed cutSize) := by
  intro step hp start
  let D := branchDenom (4*Separator.cutCap (12*2^(cutSize+1)))
  let lower := floorAt D (needed cutSize) step start
  let s := trialScale cutSize step lower
  obtain ⟨q,_,_,bad⟩ := impossible_at_switch step lower hp (le_refl cutSize)
  let ks := (List.range s.T).map (fun r => wireBlocks cutSize step s (atWidth q r) r)
  have forbid : (∀ a ∈ ks, lower ≤ a → Patch.Layer D (needed cutSize) (D*step*a)) → False := by
    intro ok
    apply bad
    intro r hr
    exact ok _ (List.mem_map_of_mem (List.mem_range.mpr hr))
  obtain ⟨a,_,_,lt,miss⟩ := failure_on (D:=D) (R:=needed cutSize) (positive_denom _) hp start ks forbid
  exact ⟨a,lt.le,miss⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end
