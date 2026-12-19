module
public import RH.Digits.Residues.Rules.IndexFamily
public import RH.Prices.Places.Correction.CashVariation

/-! An exact finite test for the lower bound on a single tensor. Proving
that a test succeeds for some finite prefix uses a family of prices
on the rational columns. There is no scale equation in these tests. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

variable {p : ℕ} [Fact p.Prime]

set_option synthInstance.maxSize 192 in
/-- Compare ordered arrays with their prime field entries. -/
local instance : DecidableEq (PrimeTable p) := by unfold PrimeTable; infer_instance

def refuses (a : PrimeTable p) (bid : Lin (PrimeTable p)) (l : ℕ) : Bool :=
  ((page p l).both (.le (.var a) bid)).reject

variable {Ω : Type*} {G : Filter Ω}

theorem refuses_iff (a : PrimeTable p) (bid : Lin (PrimeTable p)) (l : ℕ) :
    refuses a bid l = true ↔ ∀ y, (page p l).holds 0 y → bid.eval y < y a := by
  simp only [refuses,Test.reject_iff,Test.holds,Test.le_ok,Lin.eval,sub_nonpos,not_and,not_le]

theorem guaranteed {a : PrimeTable p} {bid : Lin (PrimeTable p)} {l : ℕ} (h : refuses a bid l = true)
    (J : Ice G (ZMod p)) : ∀ᶠ u in G, bid.eval (J.val u ∘ PrimeTable.name) < J.val u a.name :=
  (comply J l).mono fun _ e => (refuses_iff ..).mp h _ e

/-- On any fixed list of columns, the two restriction inequalities
eventually force equal values for every two presentations of one tensor. -/
private theorem compatible (t : Test (PrimeTable p)) :
    ∀ᶠ l : ℕ in atTop, ∀ y, (page p l).holds 0 y →
      ∃ x : Point p, Reads x t ↔ t.holds 0 y := by
  let S := t.vars.toFinset
  have pair (a b : S) : ∀ᶠ l : ℕ in atTop, ∀ y, (page p l).holds 0 y →
      a.val.name = b.val.name → y b.val ≤ y a.val := by
    by_cases e : a.val.name = b.val.name
    · exact (enforced a.val b.val (by rw [e])).mono fun _ g y h _ => g y h
    exact Eventually.of_forall fun _ _ _ eq => (e eq).elim
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr (pair a)] with l ready y pay
  have f : Function.FactorsThrough (fun a : S => y a.val) (fun a => a.val.name) :=
    fun a b e => le_antisymm (ready b a y pay e.symm) (ready a b y pay e)
  refine ⟨Function.extend (fun a : S => a.val.name) (fun a => y a.val) 0,
    Test.congr t 0 ?_⟩
  exact fun a ha => f.extend_apply 0 ⟨a,List.mem_toFinset.mpr ha⟩

private theorem sustained (a : PrimeTable p) (bid : Lin (PrimeTable p))
    (h : ∀ᶠ x in pool p, bid.eval (x ∘ PrimeTable.name) < x a.name) :
    ∀ᶠ l : ℕ in atTop, refuses a bid l = true := by
  obtain ⟨k,hk⟩ := (levels.mp h).exists
  let t := (page p k).both (.le (.var a) bid)
  classical
  have first : ∀ᶠ l : ℕ in atTop, ∀ i ∈ (inputs p k).toFinset, i ∈ inputs p l := by
    exact (eventually_all_finset _).mpr (fun i _ => inside i)
  filter_upwards [first,compatible t] with l earlier sync
  apply (refuses_iff ..).mpr
  intro y pay
  obtain ⟨x,e⟩ := sync y pay
  by_contra! bad
  have law : Reads x t := e.mpr ⟨(Test.all_ok ..).mpr (fun i hi =>
      (Test.all_ok ..).mp pay _ (earlier i (List.mem_toFinset.mpr hi))),
      (Test.le_ok ..).mpr (sub_nonpos.mpr bad)⟩
  exact (hk x law.1).not_ge (sub_nonpos.mp ((Test.le_ok ..).mp law.2))

noncomputable section
open Heat Real Topology
open scoped Classical

theorem constant (a : PrimeTable p) :
    ∀ᶠ n : ℕ in atTop, send (RationalOnly.site n) a.name = a.name := by
  have fixed : ∀ i ∈ a.name.val.supp, Unified.fixed i := by
    rw [atGrid_ok,Obj.supp_map]
    rintro _ ⟨i,_,rfl⟩
    exact site_fixed i
  exact (RationalOnly.keep_sites fixed).mono fun _ h => Subtype.ext h

def iced (p : ℕ) [Fact p.Prime] : Ice (surface p) (ZMod p) where
  toFamily := family p
  closed := Patch.settled _ _

/-- A strict margin is used only on the lower side. The price corrections
may be taken smaller than the margin, on the same rational columns. -/
theorem finite (a : PrimeTable p) {t c : ℝ} (bid : Lin (PrimeTable p)) (less : t < c)
    (val : ∀ᶠ w in surface p, bid.eval ((iced p).val w ∘ PrimeTable.name) = t)
    (h : ∀ᶠ w in surface p, c ≤ (iced p).val w a.name) :
    ∀ᶠ l : ℕ in atTop, refuses a bid l = true := by
  have pull : ∀ᶠ z in scans p, bid.eval (readAt z ∘ PrimeTable.name) < readAt z a.name := by
    rw [← Patch.projection_eq (scans p) readAt,eventually_map]
    let δ := (c-t)/2 / ((Correction.weight bid:ℝ)+1)
    have pos : 0 < (Correction.weight bid:ℝ)+1 :=
      add_pos_of_nonneg_of_pos (by exact_mod_cast Correction.weight_nn bid) one_pos
    have hd : 0 < δ := div_pos (half_pos (sub_pos.mpr less)) pos
    have cancel : δ * ((Correction.weight bid:ℝ)+1) = (c-t)/2 := div_mul_cancel₀ _ pos.ne'
    filter_upwards [h,val,Patch.close hd] with z hz eq near
    change c ≤ z.2 a.name at hz
    change bid.eval (z.2 ∘ PrimeTable.name) = t at eq
    have stable (b : PrimeTable p) : |(z.2 ∘ PrimeTable.name) b - (readAt z.1 ∘ PrimeTable.name) b| ≤ δ :=
      near b.name
    have drift := Correction.movement bid stable
    linarith only [hz,eq,(abs_le.mp drift).1,(abs_le.mp (near a.name)).2,cancel,less]
  have list : ∀ᶠ n : ℕ in atTop, ∀ b ∈ bid.vars.toFinset,
      send (RationalOnly.site n) b.name = b.name :=
    (eventually_all_finset _).mpr fun b _ => constant b
  obtain ⟨n,ok,target,exactAt⟩ := ((scanning.mp pull).and ((constant a).and list)).exists
  apply sustained a bid
  filter_upwards [ok] with u h
  rw [← bid.congr (x:=readAt (n,u) ∘ PrimeTable.name) (y:=u ∘ PrimeTable.name)
    (fun b hb => congrArg u (exactAt b (List.mem_toFinset.mpr hb)))]
  simpa only [readAt,target] using h
end

end ExactPrice.Residue.Room.Length
end
