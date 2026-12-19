module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Tangent.Split
public import RH.Digits.Recovery.Tangent.Zones
import RH.Digits.Recovery.Geometry.Fraction
import RH.Digits.Recovery.Splitting.Tree
import RH.Tactics.Pulse

/-!
# The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the representative of the retained total (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- Downward slope set for possible shallowness in the first factor. -/
def down (p : Params q) : Set Plane := {P | slope P ≤ -(2 * p.g)}

/-- Upward slope set for possible shallowness in the second factor. -/
def up (p : Params q) : Set Plane := {P | 2 * p.g ≤ slope P}

/-- Region for patching: in the degree i+1 zone, with slope in at least
one retained closed bin. -/
def routed (l : Tangent p p.psi) (i : ℕ) (b c : p.Bin) : Set Plane :=
  {P ∈ l.zone (i + 1) | ∃ w, b.Retain c w (i + 1) ∧ slope P ∈ w.I}

open Params (Bin)

variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}

theorem off_zone (hi : 1 ≤ i) (hz : P ∈ l.zone i) (h : P ∉ b.sector) : P ∈ off b := by
  have : 1 ≤ ‖P‖ :=
    (zone_one hi hz).trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  exact ⟨h, by pulse_bound p [this]⟩

theorem Ready.sector (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (ho : High p (lift D x) (off b)) :
    l.Tight i (l.rep D i x) (l.zone i ∩ b.sector) :=
  hx.tighten l (ho.restrict fun _ h => off_zone hx.pos h.1 h.2)

private theorem add_routed (hi : 1 ≤ i)
    (hP : P ∈ (l.zone 1 ∩ b.sector) ∩ down p)
    (hQ : Q ∈ (l.zone i ∩ c.sector) ∩ up p) : P + Q ∈ l.routed i b c := by
  rcases hP with ⟨⟨hzP, hsP⟩, hd⟩
  rcases hQ with ⟨⟨hzQ, hsQ⟩, hu⟩
  have hz : P + Q ∈ l.zone (i + 1) := add_comm 1 i ▸ add_mem_zone le_rfl hi hzP hzQ
  have hp := zone_pos le_rfl hzP
  have hq := zone_pos hi hzQ
  have rb := Bin.reg_of_mem hsP hp (zone_slope le_rfl hzP).le
  have rc := Bin.reg_of_mem hsQ hq (zone_slope hi hzQ).le
  have hb := (rb.sector hsP).2
  have hc := (rc.sector hsQ).2
  exact ⟨hz, Bin.exists_retain (Bin.acceptX rb hb hd) (Bin.acceptY rc hc hu)
    hp hq rfl hb hc (zone_ratio (Nat.succ_pos _) hz hzP)⟩

private theorem sector_routed (h : b.Retain c w (i + 1)) :
    l.zone (i + 1) ∩ w.sector ⊆ l.routed i b c :=
  fun _ hp => ⟨hp.1, w, h, (h.regW.sector hp.2).2⟩

private theorem off_routed (h : ¬b.Retain c w (i + 1)) :
    l.routed i b c ⊆ off w := by
  rintro P ⟨hz, w', h', hs⟩
  have hi := Nat.succ_pos i
  refine off_zone hi hz fun hw => ?_
  have e : w = w' := p.fan.unique hw (h'.regW.cover (zone_pos hi hz) hs)
  exact h (e.symm ▸ h')

private theorem pin (hi : 1 ≤ i) (hik : i + 1 ≤ p.k)
    (h : P + Q ∈ l.routed i b c) (hp : P ∉ off b) (hq : Q ∉ off c) :
    P ∈ l.strip 1 ∧ Q ∈ l.strip i := by
  have near {u : p.Bin} {X : Plane} (hx : X ∉ off u) :
      X ∈ u.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4 :=
    or_iff_not_imp_left.mpr fun hn => le_of_not_ge fun h' => hx ⟨hn, h'⟩
  rcases h with ⟨hz, w, hr, hs⟩
  have hi' := Nat.succ_pos i
  obtain ⟨hP, hQ⟩ := hr.pin_of_near hi (near hp) (near hq) rfl
    (zone_pos hi' hz) (zone_upper hi' hik hz) hs
  exact ⟨strip_of_pin hz (by simpa using hP), strip_of_pin hz hQ⟩

variable {x y : Sig n E (ZMod q)} {z : p.Bin → Sig n E (ZMod q)} {s : Finset p.Bin}

/-- On the routed region, the product of representatives agrees to high
depth with the genuine product. Here the split pieces need off-sector
depth globally (not just within the zone), so we can apply the pin. -/
private theorem product_high
    (hi : 1 ≤ i) (hik : i + 1 ≤ p.k) {X Y : Vec D n}
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
    (hX : High p X (off b)) (hY : High p Y (off c))
    (hx : High p (lift D x - X) (l.strip 1)) (hy : High p (lift D y - Y) (l.strip i)) :
    High p (lift D (x * y) - X * Y) (l.routed i b c) := by
  rw [map_mul, show lift D x * lift D y - X * Y =
    (lift D x - X) * lift D y + X * (lift D y - Y) by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  refine Deep.add
    ((High.union (hb.sub hX) hx).mul hc fun P Q h => ?_)
    (hX.mul (High.union (hc.sub hY) hy) fun P Q h => ?_)
  · by_cases hp : P ∈ off b
    · exact Or.inl (Or.inl hp)
    by_cases hq : Q ∈ off c
    · exact Or.inr hq
    exact Or.inl (Or.inr (pin hi hik h hp hq).1)
  · by_cases hp : P ∈ off b
    · exact Or.inl hp
    by_cases hq : Q ∈ off c
    · exact Or.inr (Or.inl hq)
    exact Or.inr (Or.inr (pin hi hik h hp hq).2)

/-- One vector per input pair is enough. Its total must be high off the routed region in
the zone, and the difference from the genuine product must be high on that region. -/
theorem packet_product {v : Sig n E (ZMod q)} {Z : Vec D n}
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
    (hd : l.Tight 1 (l.rep D 1 x) (down p)) (hu : l.Tight i (l.rep D i y) (up p))
    (hv : l.Models (i+1) v Z)
    (outside : High p (lift D v) (l.zone (i+1) \ l.routed i b c))
    (inside : High p (lift D (x*y) - lift D v) (l.routed i b c)) :
    l.Cong (i+1) Z (l.rep D 1 x * l.rep D i y) := by
  have hi : High p Z (l.zone (i+1) \ l.routed i b c) := by
    simpa only [sub_sub_cancel] using outside.sub (hv.high.restrict Set.sdiff_subset)
  have ht : l.Tight (i+1) Z (l.routed i b c) :=
    hv.tight.cut hi fun _ hp hn => ⟨⟨hp, hn⟩, zone_paid (Nat.succ_pos _) hik hp⟩
  let X := l.localPart hx hb
  let Y := l.localPart hy hc
  have cx := hx.cong (l := l) ⟨X.2.1, X.2.2.1.restrict zone_strip⟩
  have cy := hy.cong (l := l) ⟨Y.2.1, Y.2.2.1.restrict zone_strip⟩
  have both : l.Cong (i+1) (l.rep D 1 x * l.rep D i y) (X.1 * Y.1) := by
    rw [add_comm i 1]
    exact cx.mul cy
  refine Cong.trans ?_ both.symm
  refine Tight.patch ht (both.tight ?_)
    (fun _ h => zone_paid (Nat.succ_pos _) hik h.1) ?_
  · rw [add_comm i 1]
    exact ((hx.sector l hb).inter hd).mul ((hy.sector l hc).inter hu) fun _ hp _ =>
      add_routed hy.pos hp
  · have h := inside.add (hv.high.restrict
      (show l.routed i b c ⊆ l.zone (i+1) from fun _ hp => hp.1))
    simp only [sub_add_sub_cancel] at h
    simpa only [sub_sub_sub_cancel_left] using (product_high (l := l) hy.pos hik hb hc X.2.2.2 Y.2.2.2 X.2.2.1 Y.2.2.1).sub h

/-- The two checks on the total follow from walls, even at a shared endpoint. -/
theorem merge_packets
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hw : ∀ w, High p (lift D (z w)) (off w)) (he : b.AcceptX → c.AcceptY → ∑ w, z w = x * y) :
    High p (lift D (∑ w ∈ s, z w)) (l.zone (i+1) \ l.routed i b c) ∧
    High p (lift D (x*y) - lift D (∑ w ∈ s, z w)) (l.routed i b c) := by
  classical
  constructor
  · rw [map_sum]
    refine Deep.sum fun w h => (hw w).restrict ?_
    intro P hp
    exact off_zone (Nat.succ_pos _) hp.1 fun hP =>
      hp.2 (sector_routed ((hs w).mp h) ⟨hp.1, hP⟩)
  · by_cases ac : b.AcceptX ∧ c.AcceptY
    · rw [← he ac.1 ac.2, ← map_sub, ← Finset.sum_sdiff (Finset.subset_univ s), add_sub_cancel_right, map_sum]
      exact Deep.sum fun w h => (hw w).restrict (off_routed fun hr =>
        (Finset.mem_sdiff.mp h).2 ((hs w).mpr hr))
    · refine Deep.bot.high ?_
      rintro P ⟨-,w,hr,-⟩
      exact (ac ⟨hr.1,hr.2.1⟩).elim

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
