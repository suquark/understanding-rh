module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Splitting.PadProgram

public import RH.Digits.Arithmetic.Width
public import RH.Digits.Arithmetic.Coord

/-!
# A finite padding group for the integer split

For every value in a finite table, given `x` of log width at most `h`, write `x = rep g + (x - rep g)` for
each element `g` of a finite group `G`. The second piece still ranges in an
alphabet scarcely larger (in ratio) than `G`. Meanwhile
reducing the identity into `G` produces all two-share decompositions
of the reduction of `x`, each once.

This file isolates the lattice bounds of "An exact split in the integer lattice".
Our `Q` is taken sufficiently large depending on the field and serving also as
a size parameter, so we can use guards on the scale of `500 log Q` and use uniform bounds.
-/

noncomputable section

open NumberField Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

@[expose] public section

/-- Bounded width pad with a small-loss alphabet. -/
structure Pad (K : Type) [Field K] (Q h : ℝ) where
  /-- small alphabet (group) -/
  G : Type
  inventory : DigitLabels.Labels G
  integerKey : 𝓞 K → ℤ
  separates : Function.Injective integerKey
  /-- A box of actual integer differences. -/
  box : Set (𝓞 K)
  [groupG : AddCommGroup G]
  [finiteG : Finite G]
  [finiteBox : Finite box]
  red : 𝓞 K →+ G
  rep : G → 𝓞 K
  red_rep (g) : red (rep g) = g

  log_G : log (Nat.card G) ≤ Q ^ 6
  log_box : log (Nat.card box) ≤ log (Nat.card G) + 1 / Q ^ 496
  rep_width (g) : WidthLE (rep g) (h + 1000 * log Q)
  sub_width {x : 𝓞 K} (hx : WidthLE x h) (g) :
    WidthLE (x - rep g) (h + 1000 * log Q)

attribute [instance] Pad.groupG Pad.finiteG Pad.finiteBox

end

/-! ## The two alphabets -/

variable (K : Type) [Field K] [NumberField K] [IntegralChart K]

/-- Reduce the single integer coordinate modulo L. -/
private def reduce (L : ℕ) : 𝓞 K →+ ZMod L :=
  ((Int.castRingHom (ZMod L)).comp (chartIntegral K).toRingHom).toAddMonoidHom

/-- Choose the integer representative in [0,L). -/
private def repr (F : Type) [Field F] {L : ℕ} (g : ZMod L) : 𝓞 F :=
  g.val

variable {L : ℕ} [NeZero L]

private lemma reduce_repr (g : ZMod L) :
    reduce K L (repr K g) = g := by
  change (chartIntegral K (g.val : 𝓞 K) : ZMod L) = g
  rw [map_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma repr_width (g : ZMod L) :
    WidthLE (repr K g) (log L + widthCoordCost K) := by
  apply WidthLE.of_coord
  rw [repr, map_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
    exp_log (Nat.cast_pos.mpr (NeZero.pos L))]
  exact Nat.cast_le.mpr g.val_lt.le

/-- If |x| ≤ T, then x minus any representative lies in this interval. -/
private def window (L T : ℕ) : Set (𝓞 K) :=
  {x | chartIntegral K x ∈ Set.Icc (1 - (L : ℤ) - T) (T : ℤ)}

private def windowEquiv (L T : ℕ) :
    (window K L T) ≃ Set.Icc (1 - (L : ℤ) - T) (T : ℤ) where
  toFun x := ⟨chartIntegral K x.val, x.property⟩
  invFun z := ⟨(chartIntegral K).symm z.val, by
    change chartIntegral K ((chartIntegral K).symm z.val) ∈ Set.Icc _ _
    rw [RingEquiv.apply_symm_apply]
    exact z.property⟩
  left_inv x := Subtype.ext ((chartIntegral K).symm_apply_apply _)
  right_inv z := Subtype.ext ((chartIntegral K).apply_symm_apply _)

private lemma card_window (L T : ℕ) :
    Nat.card (window K L T) = L + 2 * T := by
  rw [Nat.card_congr (windowEquiv K L T), Nat.card_eq_fintype_card,
    ← Nat.cast_inj (R := ℤ), Int.card_fintype_Icc_of_le _ _ (by omega)]
  omega

variable {K}

private lemma window_mem {x : 𝓞 K} {T : ℕ} (hT : (chartIntegral K x).natAbs ≤ T)
    (g : ZMod L) : x - repr K g ∈ window K L T := by
  have hg := g.val_lt
  change chartIntegral K (x - repr K g) ∈ Set.Icc _ _
  rw [map_sub, repr, map_natCast, Set.mem_Icc]
  omega

/-- Only the attained coordinates affect the radius. An empty table uses radius one. -/
private def radius {E : Type} [Finite E] (x : E → 𝓞 K) : ℕ :=
  letI := Fintype.ofFinite E
  max 1 (Finset.univ.sup fun e => (chartIntegral K (x e)).natAbs)

private lemma radius_le {E : Type} [Finite E] (x : E → 𝓞 K)
    {h Q : ℝ} (hQ : 1 ≤ Q) (h0 : 0 ≤ h) (hc : exp (widthCoordCost K) ≤ Q)
    (wx : ∀ e, WidthLE (x e) h) : (radius x : ℝ) ≤ exp h * Q := by
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  apply (Nat.le_floor_iff (by positivity : 0 ≤ exp h * Q)).mp
  simp only [radius,max_le_iff,Finset.sup_le_iff,Finset.mem_univ,forall_true_left]
  constructor
  · apply Nat.le_floor
    simpa using one_le_mul_of_one_le_of_one_le (one_le_exp h0) hQ
  intro e
  apply Nat.le_floor
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have c := (wx e).coord
  rw [exp_add] at c
  exact c.trans (mul_le_mul_of_nonneg_left hc (exp_pos _).le)

private lemma round_scale {r : ℚ} {x : ℝ} (e : (r:ℝ) = x) (h : 1 ≤ x) :
    x ≤ (⌈r⌉₊:ℝ) ∧ (⌈r⌉₊:ℝ) ≤ 2*x := by
  subst x
  have u : 0 ≤ r := by exact_mod_cast (show (0:ℝ) ≤ r by linarith)
  have v : (⌈r⌉₊:ℝ) < (r:ℝ) + 1 := by exact_mod_cast Nat.ceil_lt_add_one u
  exact ⟨by exact_mod_cast Nat.le_ceil r,by linarith⟩

/-- One scale bound, independent of all input heights. -/
private lemma box_lengths {Q h : ℝ} {a : ℚ} (scale : (a:ℝ) = Q) (hQ : 1000 ≤ Q)
    (T : ℕ) (ht : 1 ≤ T) (ht' : (T : ℝ) ≤ exp h * Q) :
    let L := IntegerPad.length a T
    0 < L ∧ log L ≤ h + 498 * log Q ∧
      log (L + 2 * (T : ℝ)) - log L ≤ 1 / Q ^ 496 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  let A := ⌈a^496⌉₊
  have qbig : 1 ≤ Q^496 := one_le_pow₀ q1
  have scale' : ((a^496:ℚ):ℝ) = Q^496 := by rw [Rat.cast_pow,scale]
  obtain ⟨ha,ha'⟩ := round_scale scale' qbig
  let L := IntegerPad.length a T
  have ll : 2 * (T : ℝ) * Q^496 ≤ L := by
    change _ ≤ ((2 * T * A : ℕ) : ℝ)
    push_cast
    gcongr
  have tl : (0 : ℝ) < T := by exact_mod_cast ht
  have l' : 0 < (L : ℝ) := lt_of_lt_of_le (by positivity) ll
  refine ⟨Nat.cast_pos.mp l', ?_, ?_⟩
  · rw [log_le_iff_le_exp l']
    calc
      (L : ℝ) = 2 * (T : ℝ) * (A : ℝ) := by unfold L IntegerPad.length; push_cast; rfl
      _ ≤ 2 * (exp h * Q) * (2 * Q ^ 496) := by gcongr
      _ = 4 * exp h * Q ^ 497 := by ring
      _ ≤ Q * exp h * Q ^ 497 := by gcongr; linarith
      _ = exp (log Q + h + (497 : ℕ) * log Q) := by
        rw [exp_add, exp_add, exp_nat_mul, exp_log q0]
      _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith)
  · rw [← log_div (by positivity) l'.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one l'.ne', div_le_div_iff₀ l' (by positivity), one_mul, add_sub_cancel_left]
    exact ll

variable (K)

/-- One integer threshold suffices for both the split and the bit expansion. -/
@[expose] public def fieldCut (U : ℕ) : ℕ :=
  max 10000 (max (Nat.card (Fin (Module.finrank ℚ K))) (max (4^U) (6*U+1)))

omit [IntegralChart K] in
public lemma fieldCut_lower (U : ℕ) : 10000 ≤ fieldCut K U := le_max_left .. 

/-- For each listing of the input the program emits all pairs in exactly
the order used for adding the two new columns. -/
public def Pad.Prints {Q h : ℝ} (P : Pad K Q h) {E : Type} (x : E → 𝓞 K) :=
  ∀ (a : ℚ), (a : ℝ) = Q → ∀ (labels : DigitLabels.Labels E) (e : E),
    (P.inventory.all.map fun g => (P.integerKey (P.rep g), P.integerKey (x e - P.rep g))) =
      IntegerPad.row a (labels.all.map fun i => P.integerKey (x i)) (P.integerKey (x e))

public theorem pads_keyed {U : ℕ} (hU : widthCoordCost K ≤ U) :
    ∀ Q ≥ (fieldCut K U:ℝ), (∃ a : ℚ, (a:ℝ) = Q) → ∀ {h}, 0 ≤ h → h ≤ Q ^ 4 →
      ∀ {E : Type} [Finite E] (x : E → 𝓞 K), (∀ e, WidthLE (x e) h) →
        ∃ P : Pad K Q h, (∀ e g, x e - P.rep g ∈ P.box) ∧ Pad.Prints K P x ∧
          (∀ z, P.integerKey z = chartIntegral K z) := by
  intro Q hQ eqQ h h0 h4 E _ x wx
  obtain ⟨a,scale⟩ := eqQ
  have q : 1000 ≤ Q := le_trans (by exact_mod_cast (show 1000 ≤ fieldCut K U from
    le_trans (by decide) (fieldCut_lower K U))) hQ
  have hp : ((4^U:ℕ):ℝ) ≤ Q := le_trans (Nat.cast_le.mpr
    (le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..)))) hQ
  have hle : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  have hc : exp (widthCoordCost K) ≤ Q := by
    apply le_trans _ hp
    rw [Nat.cast_pow, Nat.cast_ofNat, ← le_log_iff_exp_le (by positivity), log_pow]
    exact hU.trans (le_mul_of_one_le_right (by positivity) hle)
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  have qlog : 0 ≤ log Q := log_nonneg q1
  have q2 : log 2 ≤ log Q := log_le_log (by norm_num) (by linarith)
  have c := (le_log_iff_exp_le q0).mpr hc
  let T := radius x
  have hT (e : E) : (chartIntegral K (x e)).natAbs ≤ T := by
    unfold T radius
    let := Fintype.ofFinite E
    exact (Finset.le_sup (f := fun z => (chartIntegral K (x z)).natAbs)
      (Finset.mem_univ e)).trans (le_max_right ..)
  let L := IntegerPad.length a T
  obtain ⟨hl, hL, hgap⟩ := box_lengths scale q T (le_max_left ..) (radius_le x q1 h0 hc wx)
  have : NeZero L := ⟨hl.ne'⟩
  let : Finite (window K L T) := Finite.of_injective _ (windowEquiv K L T).injective

  refine ⟨{
    G := ZMod L
    inventory := DigitLabels.Labels.modular L
    integerKey := chartIntegral K
    separates := (chartIntegral K).injective
    box := window K L T
    red := reduce K L
    rep := repr K
    red_rep := reduce_repr K

    log_G := ?_
    log_box := ?_
    rep_width g := (repr_width K g).mono (by linarith)
    sub_width := ?_
  }, fun e g => window_mem (hT e) g, ?_, fun _ => rfl⟩
  · rw [Nat.card_zmod]
    have : log Q ≤ Q ^ 4 :=
      (log_le_self q0.le).trans (le_self_pow₀ q1 (by decide))
    have lm : log L ≤ 500 * Q ^ 4 := by linarith
    rw [show (6:ℕ) = 2+4 by decide, pow_add]
    exact lm.trans (mul_le_mul_of_nonneg_right (by nlinarith : 500 ≤ Q ^ 2) (by positivity))
  · rw [card_window, Nat.card_zmod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        add_comm (log _), ← sub_le_iff_le_add]
    exact hgap
  · intro x hx g
    apply (hx.sub (repr_width K g)).mono
    rw [← max_add_add_right, max_le_iff]
    constructor <;> linarith
  · intro b eb labels e
    have same : b = a := by exact_mod_cast eb.trans scale.symm
    subst b
    let := Fintype.ofFinite E
    have ht := IntegerPad.bound_spec (fun i => chartIntegral K (x i)) labels
    change (((List.range L).map (fun i : ℕ => (i : ZMod L))).map
      fun g => (chartIntegral K (repr K g),chartIntegral K (x e - repr K g))) =
      IntegerPad.row a (labels.all.map fun i => chartIntegral K (x i)) (chartIntegral K (x e))
    rw [IntegerPad.row,ht,List.map_map]
    apply List.map_congr_left
    intro j hj
    have bound : j < L := List.mem_range.mp hj
    simp [Function.comp,repr,IntegerPad.shares,ZMod.val_natCast,Nat.mod_eq_of_lt bound]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
