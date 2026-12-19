module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Tactics.Pulse

public import RH.Digits.Recovery.Circuits.Circuit
public import RH.Digits.Comparison.LowSignal
public import RH.Primes.Bands.Scale
public import RH.Analysis.Windows.Dirichlet
public import RH.Bounds.PrimePowers.Low.Local
import RH.Digits.Recovery.Depth.LowBand
import RH.Digits.Recovery.Depth.Engine
public import RH.Digits.Recovery.Depth.Band
import Mathlib.NumberTheory.NumberField.Basic
import RH.Digits.Labels.Holds
import RH.Geometry.Width.Cell
import RH.Digits.Recovery.Circuits.Derived
import RH.Digits.Labels.Polytope

public import RH.Digits.Recovery.Depth.ResidueFlow

/-!
For a wire of degree d and height h we read the residual modulo q^N at
horizontal slope (2k-h/4)/d. An ordinary split has at most one unknown
summand in each direction. At a product gate, separate the two parts of
the residual and use the two tilts meeting at the retained bin.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor NumberField Propagate Rate
variable {K : Type} [Field K] [NumberField K] {E : Type} {V : View Plane E}
  {Q : DigitPrime K} {p : Params Q.q} {N n : ℕ}

private def resid (Q : DigitPrime K) (N i : ℕ) (x : 𝓞 K × 𝓞 K) : ZMod (Q.q ^ N) :=
  Q.red N (x.2 - Q.α ^ i * x.1)

private theorem read_sum {ι : Type} [Fintype ι]
    {z : ι → Sig n E (𝓞 K × 𝓞 K)} {a : Sig n E (𝓞 K × 𝓞 K)}
    (hs : ∑ i, z i = a) (l : Fin n) (d : ℕ) :
    ∑ i, (fun e => resid Q N d (z i l e)) = (fun e => resid Q N d (a l e)) := by
  subst a
  let r : (𝓞 K × 𝓞 K) →+ ZMod (Q.q ^ N) :=
    ⟨⟨resid Q N d,by simp [resid]⟩,by intros; simp [resid];ring⟩
  funext e
  simp only [Finset.sum_apply]
  exact (map_sum r (fun i => z i l e) Finset.univ).symm

private theorem read_derived {setup : Setup p V n (𝓞 K × 𝓞 K)}
    {W : View Plane E} (hw : V ≤ W)
    (first : ∀ l, W.Knows Q.q (fun e => resid Q N 1 (setup.Y l e)) (span p 1 0))
    {x : Sig n E (𝓞 K × 𝓞 K)} {d h : ℕ}
    (dx : Derived setup d h x) (hk : d ≤ p.k) (hh : h ≤ 3 * p.k) (l : Fin n) :
    W.Knows Q.q (fun e => resid Q N d (x l e)) (span p d h) := by
  induction dx generalizing l with
  | input => exact first l
  | mono dx le ih =>
    exact (ih hk (le.trans hh) l).weaken (Rate.antitone p _ le hh)
  | zero => exact View.Knows.zero.congr (fun e => by simp [resid])
  | sub dx dy ix iy =>
    exact ((ix hk hh l).sub (iy hk hh l)).congr fun e => by simp [resid];ring
  | @perm d h x π dx hπ ih =>
    let v (j : Fin n) (e : E) := resid Q N d (x j e)
    refine View.Knows.permute (v:=v) (π:=π)
      (fun j => (ih hk (Nat.le_of_succ_le hh) j).weaken
        (Rate.antitone p d (Nat.le_succ h) hh)) ?_ l
    intro i j
    have r : V.center.HoldsOn p.S (permEntry (ZMod (Q.q ^ N)) π i j) :=
      hπ.map (fun σ => if j = σ.symm i then 1 else 0)
    exact (View.Knows.at_cell (U:=p.S) r hw).weaken (control_sufficient dx.pos hh)
  | @gap d h x u a dx split ih =>
    refine gap_read (y:=fun e => resid Q N d (a l e)) dx.pos hh
      (View.Knows.at_cell ((split.held_up l).map (resid Q N d)) hw)
      (View.Knows.at_cell ((split.held_down l).map (resid Q N d)) hw) ?_
    refine (ih hk hh l).congr fun e => ?_
    rw [← split.add_eq]
    simp [resid]
    ring
  | @fan d h z dz held i ih =>
    refine fan_read (x:=fun i e => resid Q N d (z i l e)) setup.walls dz.pos hh
      (fun i => View.Knows.at_cell ((held i l).map (resid Q N d)) hw) ?_ i
    rw [read_sum (z:=z) rfl]
    exact ih hk hh l
  | @filtered d h x y z i j w dx dy hx hy eq held r ix iy =>
    refine filtered_read (z:=fun i e => resid Q N (d+1) (z i l e))
      (A:=fun e => Q.red N (Q.α ^ d * (y l e).1))
      (B:=fun e => Q.red N (x l e).2)
      setup.walls r dy.pos hk hh
      (ix p.k_pos (Nat.le_of_succ_le hh) l)
      (iy (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hh) l)
      (View.Knows.at_cell ((hx l).map (resid Q N 1)) hw)
      (View.Knows.at_cell ((hy l).map (resid Q N d)) hw)
      (View.Knows.at_cell ((hy l).map (fun t => Q.red N (Q.α^d*t.1))) hw)
      (View.Knows.at_cell ((hx l).map (fun t => Q.red N t.2)) hw)
      (fun a => View.Knows.at_cell ((held a l).map (resid Q N (d+1))) hw) ?_
    rw [read_sum eq]
    funext e
    simp [resid,pow_succ]
    ring

/-- At precision N it suffices to have a table valued modulo q^N, and to match
the multiplier only at that same precision. -/
private theorem peel_mod {Q : DigitPrime K} {p : Params Q.q}
    {n : ℕ} {setup : Setup p V n (𝓞 K × 𝓞 K)} {o}
    (ho : Pulse setup o) {lows : Fin n → Low Q E}
    (hv : ∀ l, 2 * (p.k : ℝ) ≤ (lows l).v)
    (N : ℕ)
    (hf : ∀ l, ∃ f : ZMod Q.q → ZMod (Q.q ^ N),
      ∀ e, f ((lows l).res e) = resid Q N 1 (setup.Y l e))
    {γ β : 𝓞 K} (hγ : Q.red N (γ * Q.α ^ p.k) = Q.red N β) (i : Fin n) :
    (V.withLows lows).Knows Q.q
      (fun e => Q.red N (γ * full o i e - β * lead o i e))
      (fun P => max (P 0) 0) := by
  have read (l : Fin n) :
      (V.withLows lows).Knows Q.q (fun e => resid Q N 1 (setup.Y l e)) (span p 1 0) := by
    obtain ⟨f,hf⟩ := hf l
    have hd : (V.withLows lows).center.Holds (lows l).dest
        (fun e => resid Q N 1 (setup.Y l e)) :=
      (((V.has_withLows lows l).holds.map f).mono le_sup_left).congr hf
    refine (View.Knows.of_holds_single hd).weaken fun P => ?_
    simp only [Low.dest,real_inner_smul_left,axis_inner,span,top,Nat.cast_zero,
      zero_div,sub_zero,Nat.cast_one,div_one]
    rcases le_total 0 (P 0) with hp | hp
    · exact max_le_max (mul_le_mul_of_nonneg_right (hv l) hp) le_rfl
    exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hp).trans (le_max_right ..))
      (le_max_right ..)
  have h := read_derived (V.le_withLows lows) read ho.derived le_rfl le_rfl i
  refine ((h.const_mul (Q.red N γ)).congr ?_).weaken ?_
  · intro e
    rw [resid, ← map_mul, mul_sub, ← mul_assoc, map_sub, map_sub,
      map_mul _ (_ * _), hγ, map_mul _ β]
    rfl
  · intro P
    rcases le_total 0 (P 0) with hp | hp
    · refine max_le_max (le_mul_of_one_le_left hp ?_) le_rfl
      exact (one_le_div (by exact_mod_cast p.k_pos)).mpr (top_ge le_rfl)
    exact max_le (hp.trans (le_max_right ..)) (le_max_right ..)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
