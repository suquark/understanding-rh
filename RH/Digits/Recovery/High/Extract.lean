module

public import RH.Digits.Recovery.Circuits.Spec
import Mathlib.NumberTheory.NumberField.Basic
import RH.Digits.Labels.Holds
import RH.Geometry.Width.Cell
import RH.Digits.Recovery.Geometry.Wall
import RH.Tactics.Pulse
import RH.Digits.Recovery.Circuits.CircuitMap
import RH.Digits.Arithmetic.Width

public import RH.Digits.Recovery.High.Bank
public import RH.Digits.Recovery.Signals.CircuitDeck
public import RH.Digits.Recovery.Geometry.ExactFan
import all RH.Digits.Recovery.Geometry.ExactSlopes
import all RH.Digits.Recovery.Signals.IntegerTable
import all RH.Digits.Recovery.Lower.Extract
public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Extract.Observed
open Filter NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}
variable {walls : Walls p}

open FiniteCuts

private theorem sector_of_small {i : p.Bin} {P : Plane}
    (hh : P ∈ horizon) (small : (walls.poly i).support P ≤ 3/4) :
    P ∈ i.sector := by
  have heta : p.eta ≤ 0.9 := by pulse_bound p
  exact (walls.wall i).sector (heta.trans hh.1) (small.trans (by pulse_bound p))

omit [NumberField K] in
private theorem localize {L : RowSet E (𝓞 K)}
    {i : p.Bin} {z : E → 𝓞 K} (vl : Listed L (walls.poly i) z) (hi : i.reg) :
    FromRows L z (elsewhere hi.clockSector)ᶜ := by
  apply (FromRows.cell vl).mono
  intro P h hp
  exact hp.2 (hi.clockSector_iff.mpr (sector_of_small hp.1 h))

omit [NumberField K] in
private theorem agree {L : RowSet E (𝓞 K)}
    {z : p.Bin → Sig n E (𝓞 K)} {x y : Sig n E (𝓞 K)}
    (hs : ∑ i, z i = x * y) (vl : ∀ i j, Listed L (walls.poly i) (z i j))
    {i : p.Bin} (hi : i.reg) (j : Fin n) :
    FromRows L (z i j - x j * y j) (within hi.clockSector)ᶜ := by
  classical
  have he : z i j - x j * y j = -(∑ l ∈ Finset.univ.erase i, z l j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), neg_sub, ← Finset.sum_apply, hs]
    rfl
  rw [he]
  apply FromRows.neg
  refine FromRows.total fun l hl => (FromRows.cell (vl l j)).mono ?_
  intro P hv hp
  exact (Finset.mem_erase.mp hl).1
    (Params.Bin.eq_of_sector (sector_of_small hp.1 hv) (hi.clockSector_iff.mp hp.2))

/-- The high output consists of all retained triples in each of the two
branches. Fix their order before taking any estimates. -/
private abbrev packed (walls : Walls p) (b : ℕ)
    (g : Bool → Branch p n E (𝓞 K))
    (π : Bool → E → Equiv.Perm (Fin n))
    (xOrder : Fintype (Keys p)) (wOrder : Fintype (Bool × Triples p)) : SeedBank K n E := {
    M := p.seedM
    X := Keys p
    W := Bool × Triples p
    fintypeX := xOrder
    fintypeW := wOrder
    key a := (a.1, ⟨a.2.val.1, a.2.prop.1⟩)
    Ix := sector
    Iy a := a.2.prop.regY.clockSector
    Iw a := a.2.prop.regW.clockSector
    xSites a := walls.sites a.2.val
    xGrid a := ExactSites.wall b a.2.val
    leftQ a := (ExactSites.ends b a.2.val).1
    rightQ a := (ExactSites.ends b a.2.val).2
    yLoQ a := (ExactSites.ends b a.2.val.2.1).1
    yHiQ a := (ExactSites.ends b a.2.val.2.1).2
    wLoQ a := (ExactSites.ends b a.2.val.2.2).1
    wHiQ a := (ExactSites.ends b a.2.val.2.2).2
    Uy a := walls.poly a.2.val.2.1
    x a := (g a.1).x a.2.val
    y a := (g a.1).y a.2.val.2.1
    w a := (g a.1).w a.2.val.1 a.2.val.2.1 a.2.val.2.2
    perm a := π a.1 }

/-- Extraction given packets meeting the splitting conditions.
Here `b : Bool` is the branch. We suppose any minus signs have already
been absorbed into `y` and `w`. -/
private theorem of_packets
    (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C)
    (walls : Walls p) {b : ℕ} (en : (b:ℝ) = p.B) (surface : ExactSites.Surface walls)
    (g : Bool → Branch p n E (𝓞 K))
    (π : Bool → E → Equiv.Perm (Fin n))
    (hx : ∀ b i, Held V (walls.poly i) ((g b).x i))
    (hy : ∀ b i, Held V (walls.poly i) ((g b).y i))
    (hw : ∀ b i i' i'', Held V (walls.poly i'') ((g b).w i i' i''))
    (hπ : ∀ b, V.center.HoldsOn p.S (π b))
    (hs : ∀ b (i i' : p.Bin), i.AcceptX → i'.AcceptY → ∑ i'', (g b).w i i' i'' = (g b).x i * (g b).y i')
    {A : ℝ} (ha : A ≤ Real.log m ^ C)
    (width_x : ∀ b i j e, WidthLE ((g b).x i j e) A)
    (width_y : ∀ b i j e, WidthLE ((g b).y i j e) (Real.log m ^ C))
    {o : Sig n E (𝓞 K)}
    (heq : o = ∑ b, scramble (π b) ((g b).out p.k)) :
    let bank := packed walls b g π (ExactSites.keyOrder en) (ExactSites.packetOrder en)
    bank.SeenRaw q m C V o ∧
      bank.M = p.B ^ 210 ∧ (@Fintype.card bank.X bank.fintypeX : ℝ) ≤ p.B ^ 2000 ∧
      ∀ i j e, WidthLE (bank.x i j e) A := by
  classical
  have er : ((b:ℚ):ℝ) = p.B := (Rat.cast_natCast b).trans en
  have ready : ∀ᶠ L : RowSet E (𝓞 K) in rowLists V (𝓞 K), ∀ b i j l r,
      Listed L (walls.poly l) ((g b).w i j l r) :=
    eventually_all.mpr fun b => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => eventually_all.mpr fun l =>
      eventually_all.mpr fun r => listCell _ _ (hw b i j l r)
  have count : (Fintype.card (Keys p) : ℝ) ≤ p.B ^ 2000 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    refine le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))) ?_
    pulse_bound p [p.card_bin_le]
  dsimp only
  rw [Subsingleton.elim (ExactSites.keyOrder en) (inferInstance : Fintype (Keys p)),
    Subsingleton.elim (ExactSites.packetOrder en) (inferInstance : Fintype (Bool × Triples p))]
  refine ⟨{
    M_lower := p.seedM_lower
    M_upper := p.seedM_le.trans hsize
    labels := ⟨ExactSites.indices en⟩
    packets := ⟨ExactSites.packetDeck en⟩
    card_X := (card_le hsize).1
    card_W := (card_le hsize).2
    sectors a := a.2.prop.toClock hk
    x_exact a := ExactSites.wall_spec er surface a.2.val
    slope_exact a := ExactSites.slopes er a.2.prop.1
    y_exact a := ExactSites.slopes er a.2.prop.regY
    w_exact a := ExactSites.slopes er a.2.prop.regW
    ix_bound a := a.2.prop.1.seedBound
    overlap := overlap
    width_x a j e := (width_x _ _ j e).mono ha
    width_y a := width_y _ _
    holds_x a := hx _ _
    holds_y a := hy _ _
    x_wall a P hp := by
      have strong : 2 * p.seedM ^ 10 ≤ p.W := by pulse_bound p unfold [Params.seedM]
      exact (mul_le_mul_of_nonneg_right strong (norm_nonneg _)).trans
        (walls.wall _ P (hp <| a.2.prop.1.clockSector_iff.mpr ·))
    y_wall a := wall walls a.2.prop.regY
    perm_pos a := hπ _ _ p.smul_axis_mem_S
    perm_neg a := hπ _ _ p.neg_smul_axis_mem_S
    eq := ?_
    agree := by
      filter_upwards [ready] with L cover
      intro a j
      exact agree (hs _ _ _ a.2.prop.1 a.2.prop.2.1) (cover _ _ _) a.2.prop.regW j
    localize := by
      filter_upwards [ready] with L cover
      intro a j
      exact localize (cover _ _ _ _ j) a.2.prop.regW }, rfl, count, fun a => width_x _ _⟩
  rw [heq]
  dsimp only [packed]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [out_eq]
  funext j e
  simp only [scramble, Finset.sum_apply]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Extract.Observed
