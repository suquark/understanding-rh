module
import RH.Digits.Labels.Cell

public import RH.Digits.Corrections.Expansion.Statement
import RH.Digits.Corrections.Expansion.Chunks
import all RH.Digits.Corrections.Expansion.Expansion
import RH.Digits.Comparison.LowBudget
import RH.Digits.Comparison.Charge
import RH.Digits.Labels.CenteredPrice
import RH.Geometry.Width.Width
import RH.Primes.Bands.BandOps
import RH.Digits.Arithmetic.Residue
import RH.Tactics.Scl

public import RH.Digits.Recovery.Low.PairedSites
public import RH.Digits.Corrections.Expansion.TurnMasks
import all RH.Digits.Corrections.Expansion.Result
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes PriceDescent.Window
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {Ω : Type*} {G : Filter Ω}
private lemma Bits.Build.price_pair {I E : Type} [Fintype I]
    {Q : DigitPrime K} (J : Ice G (ZMod Q.q)) (L : I → Low Q E)
    (points : I → Finset Plane) (hp : ∀ k, Cell.hull (points k) = (L k).cell) :
    ∀ᶠ u in G, J.center (Bits.Build.pads Q (fun k => insert (L k).dest (points k))) u =
      J.center (Bits.Build.pads Q (fun k => (points k))) u + charge L := by
  let a := fun k => insert (L k).dest (points k)
  let V := fun k => View.copies (a k) (id : ZMod Q.q → ZMod Q.q)
  let W := fun k => View.copies (points k) (id : ZMod Q.q → ZMod Q.q)
  filter_upwards [J.center_pi V,J.center_pi W,
    eventually_all.mpr (fun k => J.center_copies_width (ZMod Q.q) (a k)),
    eventually_all.mpr (fun k => J.center_copies_width (ZMod Q.q) (points k))]
    with u v w l r
  change J.center (View.pi V) u = J.center (View.pi W) u + charge L
  rw [v,w,charge,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold V W
  rw [l k,r k,Nat.card_zmod]
  unfold a
  rw [Cell.hull_insert,hp k,Low.charge_eq,sup_comm]
  ring

@[expose] public def PairBitsThm (Ω : Type*) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IntegralChart K] (Q : DigitPrime K),
  ∀ (p : Params), Q.C ≤ p.B → Q.h ≤ p.r → Q.q = p.q →
  Bits.Expansion K p.B →
  ∀ (C u : ℕ), p.B ^ 500 ≤ u → u ≤ p.m → p.M ≤ (p.m : ℝ) ^ C →
  ∀ (E : Type) [Finite E] (V : View Plane E) (n : ℕ),
  ∀ (X : Type) [Fintype X], DigitOrder X → Fintype.card X ≤ p.m ^ C →
  ∀ (x : X → Fin n → E → 𝓞 K) (U : X → Cell),
  ∀ (sites : X → Finset Plane), (∀ a, Cell.hull (sites a) = U a) →
  ∀ grids : X → Finset ExactSites.Coord,
  (∀ a, (grids a).image ExactSites.point = sites a) →
  (∀ a j e, WidthLE (x a j e) p.B) →
  (∀ a j, V.center.HoldsOn (U a) (x a j)) →
  (∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
    ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P) →
  ∃ b : Bits Q p C u V n x U, Nonempty (DigitOrder b.Bit) ∧ b.Specified grids ∧ ∀ {G : Filter Ω} (J : Ice G (ZMod Q.q)),
    ∀ᶠ u in G, J.center b.freshPlus u = J.center b.fresh u + charge b.low

open Bits Build in
public theorem bits_thm_pair (Ω : Type*) : PairBitsThm Ω := by
  intro K _ _ _ Q p hC hdepth heq d C u hu hu' hM E _ V n X _ order hX x U sites hull grids printedSites wx hx hwall
  have hq : Q.C ≤ p.B ∧ Q.c ≤ p.B := by
    refine ⟨hC,?_⟩
    have hi : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have hq' : (Q.q:ℝ) ≤ p.B := Nat.cast_le.mpr (heq ▸ p.B_lower)
    exact (div_le_self (Real.log_nonneg (by exact_mod_cast Q.q_one_lt.le)) hi).trans
      ((Real.log_le_self (by positivity)).trans hq')
  obtain ⟨hv, hu₀, hr, heta, hh₀, hh⟩ := basic_bounds hq hu
  have hq₁ : (1 : ℝ) < Q.q := by exact_mod_cast Q.prime_q.one_lt
  -- One pad per entry/lane/bit/chunk.
  let I := Idx X n (Places p.B) p
  let ord : DigitOrder I := maskOrder order n p.B
  let Fresh := I → ZMod Q.q
  let points (k : I) := sites k.1
  let fresh : View Plane Fresh := pads Q points
  let bit a j b (e : E × Fresh) := readBit K p.B b (x a j e.1)
  let pad (k : I) (e : E × Fresh) := Q.repOne (e.2 k)
  have bit_held a j b : (V.prod fresh).center.HoldsOn (U a) (bit a j b) :=
    ((hx a j).map (readBit K p.B b)).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1)
  have pad_held k : (V.prod fresh).center.HoldsOn (U k.1) (pad k) := by
    rw [← hull k.1]
    exact View.holdsOn_hull_iff.mpr fun _ hvtx =>
      .actual fun _ _ h => congrArg Q.repOne (h.1.2 k hvtx)
  -- Mask bit with pad.
  have F (i) := freq_pos p hu₀ i
  have F' (i) := lt_mul_of_one_lt_left (F i) hq₁
  let band (i) := Band.single (F i) (F' i)
  let bands := Bits.intervals p.q p.m p.B u
  have cutCode (i) : (band i).intervals =
      (bands i).image (fun v => ((v.1:ℝ),(v.2:ℝ))) := by
    simp only [band,Band.single,Finset.image_singleton,bands,Bits.intervals,freq,chunkStart,Params.a,Params.k,heq]
    push_cast
    rfl
  let signal (k : I) (e : E × Fresh) : ℤ := Bits.masked p.B k.2.2.1
    (chartIntegral K (x k.1 k.2.1 e.1)) (chartIntegral K (Q.β p.r)) (chartIntegral K (pad k e))
  have restore (k : I) (e : E × Fresh) :
      (signal k e : 𝓞 K) = Q.β p.r * bit k.1 k.2.1 k.2.2.1 e + pad k e :=
    Bits.masked_cast p.B _ _ _ _
  let L (k : I) : Low Q (E × Fresh) :=
    { x := fun e => signal k e
      h := height Q p
      cell := U k.1
      S := band k.2.2.2
      s := freq p u k.2.2.2
      v := p.V
      h_nonneg := hh₀
      width := fun e => by rw [restore]; exact Build.low_width hq (d.bits _ _) _
      fundamental := Band.fundamental_single (F _) (F' _) hq₁ rfl
      s_pos := F _
      s_le := by simp only [band, Band.carrier_single]; exact fun {_} h => h.1
      v_pos := hv }
  have res (k e) : (L k).res e = e.2 k := by
    simp only [Low.res, L, restore, pad, Function.comp_apply, map_add, map_mul,
      Q.res_β hdepth, zero_mul, zero_add, Q.res_repOne]
  -- Assemble, applying the pricing and budget lemmas above.
  refine ⟨{
    Fresh := Fresh
    fresh := fresh
    copies := .ofSites (ZMod Q.q) points
    onGrid := ⟨_,DigitLabels.output_law ord (DigitLabels.Labels.modular Q.q)
      points (fun k => grids k.1) (fun k z => by
        unfold points
        rw [← printedSites k.1,Finset.mem_image])⟩
    order := ord
    freshPlus := pads Q (fun k => insert (L k).dest (points k))
    Bit := Places p.B
    bit := bit
    c := Bits.coeff K p.B
    card_le := d.card_le
    rep := fun _ _ _ => d.rep _ (wx _ _ _)
    c_width := d.width
    bit_idem := fun _ _ _ _ => d.bits _ _
    bit_held := bit_held
    pad := fun a j b i => pad (a, j, b, i)
    pad_width := fun _ _ _ _ _ => Build.pad_width hq _
    pad_held := fun a j b i => pad_held (a, j, b, i)
    pad_at := ?_
    low := L
    lowOK := ?_
    low_x := fun a j b i e => restore (a,j,b,i) e
    low_width := fun k => (L k).width
    eta_le := heta
    low_cell := fun _ => rfl
    low_v := fun _ => rfl
    bands := fun k => bands k.2.2.2
    band_eq := fun k => cutCode k.2.2.2
    cover := ?_
    withLows_eq := pads_withLows V L points res
  }, ⟨DigitOrder.optional (2*p.B)⟩, ?_, fun J => Build.price_pair J L points (fun k => hull k.1)⟩
  · intro a j b i e e' h
    exact congrArg Q.repOne (h.1.2 (a, j, b, i) (Finset.mem_insert_self ..))
  · exact Build.lowOK hu hu' hM hX d.card_le hwall L (fun _ => hh)
      (fun _ => rfl) (fun _ => rfl) (fun _ => inv_freq_le p hu₀ _)
      (fun _ => Band.card_single (F _) (F' _))
      (fun k => by
        simp only [L,restore]
        exact (bit_held k.1 k.2.1 k.2.2.1).map₂ (pad_held k) (fun b a => Q.β p.r * b + a))
  · intro l hl hl'
    obtain ⟨i, hi⟩ := exists_good_freq p hu₀ (by exact_mod_cast hu') hl hl'
    refine ⟨i, fun s hs hs' => ?_⟩
    obtain ⟨hlo, hhi, h⟩ := hi s hs hs'
    refine ⟨fun _ _ _ => ?_, h⟩
    change l * s ∈ interior (band i).carrier
    unfold band
    rw [Band.carrier_single, interior_Icc, heq]
    exact ⟨hlo, hhi⟩

  · refine ⟨Equiv.refl _,Equiv.refl _,?_,fun _ => rfl,fun _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl,?_⟩
    · intro z l r
      change (∀ i : I, z ∈ sites i.1 → l i = r i) ↔
        (∀ i : I, z ∈ (grids i.1).image ExactSites.point → l i = r i)
      simp only [printedSites]
    · intro a j b i
      change Bits.intervals p.q p.m p.B u i = _
      rw [heq]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
