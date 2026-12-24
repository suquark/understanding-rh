-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Bounds.PrimePowers.Sensors.Read
public import RH.Bounds.PrimePowers.Readout.Read
public import RH.Coefficients.Phase.Basic
public import RH.Analysis.Windows.Dirichlet
public import RH.Tensor.Scalars.Value

/-! The physical sensor has two shares. Each increasing line belongs to
the first share, and each decreasing line belongs to the second. Use the
two-line rule only for strictly positive decreasing intercepts. -/
public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Primes
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace Activation.Sensors

variable {L : Type}

lemma applied_tag {R X : Type} [CommRing R] {p : ℕ}
    {T : Bose R L X} {x : L → R} {t : Tent} {j : t.mask.Y → X}
    (h : t.mask.Applied T j (Signal.C x)) (hd : ∀ l, (p : R) ∣ x l ^ p - x l) :
    Bose.Tag T p 1 (Signal.C x) (t.mask.profile.rescale p) := by
  let line (k : t.I × Option t.J) :=
    ((t.head k.1).pair.pl ⊓ (t.branch k.2).pair.pl).rescale (p : ℝ)
  have pair (k : t.I × Option t.J) : Bose.Tag T p 1 (Signal.C x) (line k) := by
    obtain ⟨i,r⟩ := k
    by_cases pos : 0 < (t.branch r).b
    · have right : T.Taps (Signal.var (j ())) (t.branch r).pair := by
        have loc : (t.branch r).pair = t.mask.sideFacet () r := by cases r <;> rfl
        rw [loc]
        exact h.sideFacet () r
      refine Bose.Tag.two (h.head i) right ?_ hd (t.head_neg i) pos
      change Signal.C x = Signal.C x - (∑ u : Unit, Signal.var (j u)) + Signal.var (j ())
      simp
    have base : Bose.Tag T p 1 (Signal.C x) (Pair.pl 0) := .read (.tap (.center x))
    refine base.mono ?_
    intro P
    simp only [line, PL.rescale_apply, PL.inf_apply, Pair.pl_apply, Line.pair_apply,
      Pair.pl_zero, PL.zero_apply]
    apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
    rcases le_total (((p : ℝ) • P) 0) 0 with hl|hr
    · exact (min_le_left ..).trans ((Line.mono (t.head_pos i).le hl).trans
        (by simpa using (t.head_neg i).le))
    · have neg : (t.branch r).a ≤ 0 := by
        cases r with
        | none => exact t.row_neg.le
        | some u => exact (t.side_neg u).le
      exact (min_le_right ..).trans ((Line.anti neg hr).trans (by simpa using le_of_not_gt pos))
  have all := finSup_induction (f:=line) (P:=Bose.Tag T p 1 (Signal.C x))
    (fun _ _ a b => a.sup b) pair
  refine all.mono ?_
  intro P
  rw [PL.finSup_apply, le_finSup_iff]
  obtain ⟨i,hi⟩ := exists_eq_finSup (fun i => t.head i (((p : ℝ) • P) 0))
  obtain ⟨r,hr⟩ := exists_eq_finSup (fun r => t.branch r (((p : ℝ) • P) 0))
  refine ⟨(i,r),?_⟩
  simp only [line, PL.rescale_apply, PL.inf_apply, Pair.pl_apply, Line.pair_apply,
    Tent.mask_profile, Tent.W, Tent.f, Tent.g]
  rw [hi,hr,finSup_eq_sup',finSup_eq_sup']

lemma Has.root_at {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {S : Sensors (𝓞 K) L} {z : L → 𝓞 K} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    Bose.Tag ((S.map v.toWhole).bose V) v.resPrime.val 1 (Signal.C (v.toWhole ∘ z))
      (t.mask.profile.rescale v.resPrime.val) := by
  obtain ⟨i,rfl,rfl⟩ := h
  refine applied_tag (V.applied_maskBose (S.map v.toWhole).masks (S.map v.toWhole).z i) ?_
  intro l
  let : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  obtain ⟨n,hn⟩ := OAI.NumberTheory.Transcendence.Arith.integer_coordinates v.decode.symm (S.z i l)
  have hd : (v.resPrime.val : ℤ) ∣ n ^ v.resPrime.val - n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ZMod.pow_card]
  simpa only [RingHom.comp_apply, Function.comp_apply, map_natCast, map_sub, map_pow, hn] using
    map_dvd (v.toWhole.comp (Int.castRingHom (𝓞 K))) hd

end Activation.Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
