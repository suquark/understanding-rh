module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Tangent.Grades
public import RH.Digits.Recovery.Geometry.Bins
public import RH.Digits.Recovery.Circuits.Sig
public import RH.Digits.Recovery.Depth.SeedDepth

/-!
# Local representatives

We use a fixed symbolic split per genuine vector and degree. The local part
`l.rep` obeys the graded bound when the vector is ready (has depth both
at the common wall and at the curved profile on the band). More precisely
it is tight on the zone, by `locate`. The `l.rem` remainder has high depth
on the wider strip.

When multiplying two inputs, each input comes with one specified bin.
Request the same split with precisely that extra wall. Both local pieces
represent the same signal, so they agree to the required graded precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- Interpret genuine vectors. -/
def lift (D : Depth q E) : Sig n E (ZMod q) →+* Vec D n :=
  D.ι.toRingHom.compLeft (Fin n)

/-- The common wall and the guaranteed seed band in units of c. -/
def starting (p : Params q) (i : ℕ) (P : Plane) : ℝ :=
  max (p.W * max 0 (-p.T * P 0 - P 1)) (p.seedDep i P / p.c)

/-- Degree in range, with wall and band bounds as needed for localization. -/
structure Ready (p : Params q) (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) : Prop where
  pos : 1 ≤ i
  le : i ≤ p.k
  profile : Deep p (lift D x) (starting p i)

/-- Off sector and sufficiently far from zero, the bin wall gives high depth. -/
def off (b : p.Bin) : Set Plane :=
  {P | P ∉ b.sector ∧ p.B ^ 4 ≤ p.W * ‖P‖}

variable (l) {i : ℕ} {x : Sig n E (ZMod q)}

theorem penalty_isPL (i : ℕ) : IsPL (l.penalty i) := by
  have hx : IsPL (fun P => P 0) := by
    convert IsPL.pair ⟨PiLp.single 2 0 1, 0⟩ using 1
    ext
    simp [EuclideanSpace.inner_single_left]
  let t := (i : ℝ)⁻¹ • PL.mk _ hx - PL.const l.t0
  let f := (p.B ^ 20) • ((t ⊔ -t) - PL.const ((p.B ^ 3)⁻¹))
  convert f.isPL using 1
  ext
  simp [f, t, penalty, dev, div_eq_inv_mul, abs_eq_max_neg]

def split {f : Plane → ℝ} (hx : Deep p (lift D x) f) (i : ℕ) :
    {y : Vec D n // Deep p y (fun P => f P + max 0 (l.penalty i P)) ∧
         Deep p (lift D x - y) (fun P => f P + max 0 (-l.penalty i P))} := by
  let g := PL.mk _ (l.penalty_isPL i)
  let L := p.c • (0 ⊔ g)
  let R := p.c • (0 ⊔ -g)
  have h : ∀ P : Plane, min (L P) (R P) ≤ 0 := by
    intro P
    rcases le_total (g P) 0 with h | h
    · exact min_le_of_left_le (by simp [L, h])
    · exact min_le_of_right_le (by simp [R, h])
  let y := fun a => D.split (x := x a) (hx a) L R h
  exact ⟨fun a => (y a).1, fun a => (y a).2.1.mono fun _ => (mul_add ..).le,
    fun a => (y a).2.2.mono fun _ => (mul_add ..).le⟩

def localPart (hx : Ready p D i x) {S : Set Plane} (hS : High p (lift D x) S) :
    {y : Vec D n // l.Tight i y (l.zone i) ∧
      High p (lift D x - y) (l.strip i) ∧ High p y S} := by
  let y := split l (hx.profile.sup hS) i
  refine ⟨y.1, y.2.1.mono fun P => ?_, y.2.2.high fun P hP => ?_, y.2.1.high fun P hP => ?_⟩
  · refine le_trans ?_ (add_le_add (le_max_left ..) le_rfl)
    rcases lt_or_ge (starting p i P + max 0 (l.penalty i P)) (l.aff i P + p.zeta) with h | h
    · have hb (hp : P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2)) :
          i * p.psi (P 0 / i) ≤ starting p i P := by
        unfold starting
        apply le_max_of_le_right
        rw [Params.seedDep, ite_eq_left ⟨hp.1, hp.2⟩, mul_assoc, mul_div_cancel_left₀ _ p.c_pos.ne']
      obtain ⟨ha,hP⟩ := locate hx.pos hx.le (P := P) (le_max_left ..) hb h
      exact (ask_on hP).le.trans ha
    · exact ask_le.trans h
  · apply (le_max_of_le_right (strip_penalty hP)).trans
    exact le_add_of_nonneg_left (le_max_of_le_right cap_nonneg)
  · exact (le_max_of_le_right (cap_on hP).ge).trans
      (le_add_of_nonneg_right (le_max_left ..))

theorem emptyWall (p : Params q) (D : Depth q E) (x : Sig n E (ZMod q)) :
    High p (lift D x) ∅ :=
  Deep.bot.high (by simp)

variable (D)

open scoped Classical in
/-- A total notation. The identity below gives the explicit value on every requested input. -/
@[no_expose] def rep (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  if h : Ready p D i x then (l.localPart h (emptyWall p D x)).1 else 0

/-- Remainder of a signal at this degree. -/
def rem (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  lift D x - l.rep D i x

variable {D}

namespace Ready

theorem rep_eq (hx : Ready p D i x) :
    l.rep D i x = (l.localPart hx (emptyWall p D x)).1 := by
  rw [rep, dite_eq_left hx]

theorem tight (hx : Ready p D i x) : l.Tight i (l.rep D i x) (l.zone i) := by
  rw [hx.rep_eq l]
  exact (l.localPart hx (emptyWall p D x)).2.1

theorem rem_high (hx : Ready p D i x) : High p (l.rem D i x) (l.strip i) := by
  rw [rem, hx.rep_eq l]
  exact (l.localPart hx (emptyWall p D x)).2.2.1

/-- Tighten possible shallowness using the genuine vector's high depth on
an exceptional set. Only high depth within the zone matters. -/
theorem tighten (hx : Ready p D i x) {S : Set Plane}
    (h : High p (lift D x) (l.zone i \ S)) : l.Tight i (l.rep D i x) (l.zone i ∩ S) := by
  have hr := (hx.rem_high l).restrict (show l.zone i \ S ⊆ l.strip i from
    Set.sdiff_subset.trans zone_strip)
  have hs : High p (l.rep D i x) (l.zone i \ S) := by
    simpa only [rem, sub_sub_cancel] using h.sub hr
  exact (hx.tight l).cut hs fun P hP hne =>
    ⟨⟨hP, fun hm => hne ⟨hP, hm⟩⟩, zone_paid hx.pos hx.le hP⟩

/-! ## Linear relations -/

end Ready

/-- Agreement near the tangent. These relations add even if intermediate
partial sums are not themselves known to be ready. -/
structure Models (i : ℕ) (x : Sig n E (ZMod q)) (y : Vec D n) : Prop where
  tight : l.Tight i y (l.zone i)
  high : High p (lift D x - y) (l.zone i)

theorem Ready.models (hx : Ready p D i x) : l.Models i x (l.rep D i x) :=
  ⟨hx.tight l, (hx.rem_high l).restrict zone_strip⟩

variable {l} {y : Vec D n}

theorem Models.sub {x' : Sig n E (ZMod q)} {y' : Vec D n}
    (h : l.Models i x y) (h' : l.Models i x' y') : l.Models i (x - x') (y - y') := by
  refine ⟨h.tight.sub h'.tight, ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact h.high.sub h'.high

theorem Models.sum {ι : Type*} {s : Finset ι} {x : ι → Sig n E (ZMod q)}
    {y : ι → Vec D n} (h : ∀ a ∈ s, l.Models i (x a) (y a)) :
    l.Models i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).tight, ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Deep.sum fun a ha => (h a ha).high

/-- In particular, linear relations transfer to congruences on representatives. -/
theorem Ready.cong (hx : Ready p D i x) (h : l.Models i x y) :
    l.Cong i (l.rep D i x) y := by
  refine (hx.tight l).patch h.tight (fun _ => zone_paid hx.pos hx.le) ?_
  simpa only [sub_sub_sub_cancel_left] using h.high.sub (hx.models l).high

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
