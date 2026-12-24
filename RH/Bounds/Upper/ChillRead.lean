-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Upper.ChillChange
public import RH.Bounds.Upper.DemandQuote
public import RH.Certificates.Detection.RationalBase
public import RH.Prices.Places.Sampling.JFactor
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit
open Window
variable {K : Subfield ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {X Y : Type} [Finite X] [Finite Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U : X → 𝓞 ℚ} {δ : ℝ}

namespace Sheet
variable (b : Sheet K p)

abbrev price (n : ℕ) (u : ℕ × Unified.Row K) (x : Live (ZMod p) Plane) : ℝ :=
  let r := (Live.exists_raw x).choose
  b.pay n r.lay (rep ∘ r.val) u

omit [Finite X] in include b in
lemma rep_ne {T : X → ZMod p} (nz : T ≠ 0) : rep ∘ T ≠ 0 :=
  b.lifted (by rwa [read_vec])

lemma price_of (n : ℕ) (u : ℕ × Unified.Row K) {T : X → ZMod p} (nz : T ≠ 0) :
    b.price n u (Live.of L T nz) = b.pay n L (rep ∘ T) u := by
  let x := Live.of L T nz
  let r := (Live.exists_raw x).choose
  obtain ⟨hr,eq⟩ := (Live.exists_raw x).choose_spec
  have e : r.obj = (Raw.of L T).obj := congrArg Subtype.val eq
  obtain ⟨k,iso,kh⟩|⟨a,_⟩ := Raw.obj_eq.mp e
  · change b.pay n r.lay (rep ∘ r.val) u = _
    rw [pay,pay,(b.heat n).on_live _ _ (faithful b.j (b.rep_ne hr)),
      (b.heat n).on_live _ _ (faithful b.j (b.rep_ne nz))]
    apply congrArg ((b.heat n).val u)
    apply Subtype.ext
    apply Raw.obj_eq.mpr
    exact .inl ⟨k,iso,fun i => congrArg b.j (congrArg rep (kh i))⟩
  exact (hr a).elim

lemma alongside {T : X → 𝓞 ℚ} {U : X → ZMod p} (nu : U ≠ 0)
    (eq : b.ρ ∘ T = U) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ u in Probe.series b.Z,
      |b.price n u (Live.of L U nu) - b.pay n L T u| ≤ δ := by
  simp_rw [b.price_of]
  exact b.change L (by rwa [eq]) (by rw [read_vec,eq]) hd

def source := (atTop : Filter ℕ).bind (fun n =>
  (Probe.series b.Z).map (fun u => (n,u)))

abbrev measured (z : ℕ × ℕ × Unified.Row K) := b.price z.1 z.2

abbrev lock := Patch.closeRows b.source b.measured

open PriceDescent.Named.Joint (period absorbs period_ge)

lemma exact_factor (a : ℚ) (ha : 0 < a) {d : ℕ} (hd : a.den ≤ d+1) :
    Probe.factor (a:ℝ) (period d) = a := by
  obtain ⟨m,hm⟩ := absorbs a.den_pos hd
  let n := period d
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hp : 0 < (a:ℝ)*((n:ℝ)+1) := by positivity
  let j := ⌈(a:ℝ)*((n:ℝ)+1)⌉₊
  have den : (n:ℝ)+1 = (↑a.den:ℝ)*m := by exact_mod_cast hm
  have num : (a:ℝ) * ((n:ℝ)+1) = (((a.num*(m:ℤ):ℤ)):ℝ) := by
    have h : (a.den:ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have e := ((div_eq_iff h).mp (Rat.num_div_den a)).symm
    have f : (a:ℝ) * (a.den:ℝ) = (a.num:ℝ) := by exact_mod_cast e
    rw [den,←mul_assoc,f]
    push_cast
    rfl
  have integer : (j:ℤ) = a.num*(m:ℤ) := by
    have h1 : (a:ℝ)*((n:ℝ)+1) ≤ j := Nat.le_ceil _
    have h2 : (j:ℝ) < (a:ℝ)*((n:ℝ)+1)+1 := Nat.ceil_lt_add_one hp.le
    rw [num] at h1 h2
    have k : a.num*(m:ℤ) ≤ j := by exact_mod_cast h1
    have l : (j:ℤ) < a.num*(m:ℤ)+1 := by exact_mod_cast h2
    omega
  have h : 1 ≤ j := Nat.ceil_pos.mpr hp
  change (↑(max 1 j) : ℚ) / ((n:ℚ)+1) = _
  rw [max_eq_right h,div_eq_iff (by positivity)]
  rw [← integer] at num
  exact_mod_cast num.symm

/-- Choose one lift precision and one mesh for an arbitrary finite
request, before receiving the row. At that mesh every specified
rational column and positive rational scale is unchanged. -/
theorem fixed_columns (I : Finset (Obj K Plane)) (D : Finset ℚ)
    (sites : ∀ x ∈ I, gridColumn x) (scales : ∀ a ∈ D, 0 < a)
    {P : _ → Prop} (tests : ∀ᶠ z in b.lock, P z) :
    ∃ r n : ℕ, (∀ x ∈ I, Obj.map (stepTo n) x = x) ∧
      (∀ a ∈ D, Probe.factor (a:ℝ) n = a) ∧
      ∀ᶠ u in plus b.Z, ∃ y, P ((r,n,u),y) := by
  have supply : ∀ᶠ z in b.source, ∃ y, P (z,y) := by
    rw [← Patch.projection_eq b.source b.measured,eventually_map]
    exact tests.mono fun z h => ⟨z.2,h⟩
  simp only [source,eventually_bind,eventually_map] at supply
  obtain ⟨r,hr⟩ := supply.exists
  have keep : ∀ᶠ d : ℕ in atTop, ∀ x ∈ I, Obj.map (stepTo (period d)) x = x :=
    (eventually_all_finset I).mpr fun x h => ExactPrice.RationalOnly.same (sites x h)
  have rate : ∀ᶠ d : ℕ in atTop, ∀ a ∈ D, Probe.factor (a:ℝ) (period d) = a := by
    apply (eventually_all_finset D).mpr
    intro a ha
    exact (eventually_ge_atTop a.den).mono fun _ e => exact_factor _ (scales a ha) (e.trans (Nat.le_succ _))
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((Probe.level b.Z).mp hr)
  obtain ⟨d,hs,hd,h⟩ := (keep.and (rate.and (eventually_ge_atTop n))).exists
  exact ⟨r,period d,hs,hd,hn _ (h.trans (period_ge _))⟩

lemma on_inputs (t : Set (Unified.Row K)) (h : ∀ᶠ z in b.lock, z.1.2.2 ∈ t) :
    ∀ᶠ u in plus b.Z, u ∈ t := by
  have ret := fixed_columns b (∅ : Finset (Obj K Plane)) (∅ : Finset ℚ)
    (fun x hx => (Finset.notMem_empty x hx).elim)
    (fun a ha => (Finset.notMem_empty a ha).elim)
    (P:=fun z => z.1.2.2 ∈ t) h
  obtain ⟨r,n,_,_,pay⟩ := ret
  filter_upwards [pay] with u hu
  obtain ⟨_,hy⟩ := hu
  exact hy

lemma on_outputs (t : Set (Unified.Row K)) (h : ∀ᶠ u in plus b.Z, u ∈ t) :
    ∀ᶠ z in b.lock, z.1.2.2 ∈ t := by
  rw [← Probe.forget b.Z,eventually_map] at h
  have hz : ∀ᶠ z in b.source, z.2.2 ∈ t := by
    simp only [source,eventually_bind,eventually_map]
    exact Eventually.of_forall fun _ => h
  rw [← Patch.projection_eq b.source b.measured,eventually_map] at hz
  exact hz

lemma recover : Filter.map (fun z => z.1.2.2) b.lock = plus b.Z :=
  Filter.ext fun t => ⟨b.on_inputs t,b.on_outputs t⟩

end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
