module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Signals.LabelFresh
public import RH.Digits.Corrections.Expansion.Expansion

public import RH.Digits.Corrections.Polynomial.Params
public import RH.Digits.Comparison.LowSignal
public import RH.Prices.Rules.Defs
public import RH.Prices.Views.Expansion

/-!
# Interface for bit and pad preparation

The sole physical tensor extension here is adjoining independent labels (pads).
Once their residues are revealed, padding is completely transparent, so for
pricing both without and with low reads, this extension tensors in an
independent view `fresh` or `freshPlus`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField OAI.NumberTheory.Transcendence.Tensor

/-- Each fresh coordinate is copied to a specified finite set of sites. -/
inductive Copied : {E : Type} → [Finite E] → View Plane E → Prop
  | ofSites {I : Type} [Fintype I] (G : Type) [Finite G] [Nonempty G]
      (s : I → Finset Plane) :
      Copied (View.pi fun i => View.copies (s i) (id : G → G))

/-- Indexing of pads = shared low signals: entry in the list, lane, bit and chunk. -/
abbrev Bits.Idx (X : Type) (n : ℕ) (Bit : Type) (p : Params) :=
  X × Fin n × Bit × Fin p.B

/--
Given localized `x` (the paper's `x⁺`) on `U`, decompose into bits, tensor in a
fresh factor and prepare low signals. The size bound at input uses exponent
`C`; `u` corresponds to the scale slack base `b`.

The conclusion is packaged as a structure. Intended consumer is aggregation
of all the jobs over the high seed; for any fixed job the chosen inputs
`bit` and its pads and their supporting sites are accessible here.
-/
structure Bits {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (p : Params)
    (C u : ℕ) {E : Type} [Finite E] (V : View Plane E) (n : ℕ)
    {X : Type} [Fintype X] (x : X → Fin n → E → 𝓞 K) (U : X → Cell) where
  /- New tensor factor, either raw or enhanced by low reads. -/
  Fresh : Type
  [finite : Finite Fresh]
  [nonempty : Nonempty Fresh]
  fresh : View Plane Fresh
  copies : Copied fresh
  onGrid : DigitLabels.Printed fresh
  freshPlus : View Plane Fresh
  /- Bit decomposition of the localized list. -/
  Bit : Type
  [fintype : Fintype Bit]
  order : DigitOrder (Bits.Idx X n Bit p)
  bit : X → Fin n → Bit → E × Fresh → 𝓞 K
  c : Bit → 𝓞 K
  card_le : Fintype.card Bit ≤ p.B ^ 3
  rep (a j e) : ∑ b, c b * bit a j b e = x a j e.1
  c_width (b) : WidthLE (c b) ((p.B : ℝ) ^ 2)
  bit_idem (a j b e) : bit a j b e = 0 ∨ bit a j b e = 1
  bit_held (a j b) : (V.prod fresh).center.HoldsOn (U a) (bit a j b)
  /- Pads. -/
  pad : X → Fin n → Bit → Fin p.B → E × Fresh → 𝓞 K
  pad_width (a j b i e) : WidthLE (pad a j b i e) ((p.B : ℝ) ^ 2)
  pad_held (a j b i) : (V.prod fresh).center.HoldsOn (U a) (pad a j b i)
  pad_at (a j b i) : (V.prod freshPlus).center.Has (p.V • axis) (pad a j b i)
  /- Lows formed by masking the bits with pads. -/
  low : Bits.Idx X n Bit p → Low Q (E × Fresh)
  lowOK : LowOK (V.prod fresh) n low (p.m * (u : ℝ) ^ 10)
    ((p.m : ℝ) ^ (100 * (C + 1)))
  low_x (a j b i e) :
    (low (a, j, b, i)).x e = Q.β p.r * bit a j b e + pad a j b i e
  low_width (k e) : WidthLE ((low k).x e) ((p.B : ℝ) ^ 2 + p.r * Q.c)
  eta_le : p.r * Q.c ≤ (p.B : ℝ) ^ 402
  low_cell (k) : (low k).cell = U k.1
  low_v (k) : (low k).v = p.V
  bands : Bits.Idx X n Bit p → Finset (ℚ × ℚ)
  band_eq (k) : (low k).S.intervals = (bands k).image (fun v => ((v.1:ℝ),(v.2:ℝ)))
  cover (l : ℝ) (hl : 1 / (u : ℝ) ≤ l) (hl' : l ≤ u) :
    ∃ i, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      (∀ a j b, l * s ∈ interior (low (a, j, b, i)).S.carrier) ∧ 1 < p.V * s
  /- Birth pricing. -/
  withLows_eq : (V.prod fresh).withLows low = V.prod freshPlus

attribute [instance] Bits.finite Bits.nonempty Bits.fintype

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
