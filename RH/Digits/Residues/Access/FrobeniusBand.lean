module
public import RH.Geometry.Integration.Upper
public import RH.Digits.Residues.Access.LinearBand

@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open UniformDigits.BinomialRead.Columns
open scoped Classical InnerProductSpace
namespace ArcCost

variable {ρ : PL} {A δ : ℝ}

/-- A single profile reaches the target on a complete multiplicative period
starting just above 1. Only the outer edge of the original band is enlarged. -/
theorem cover_band {q : ℕ} {g : PL} {D : ℝ} (v : Plane)
    (hq : 1 < (q:ℝ)) (ha : 0 < A) (hd : 0 < δ)
    (lev : ∀ p, ρ p = max (⟪v,p⟫_ℝ / A) 0) (hρ : ρ.Homog) (hp : ∀ p, 0 ≤ ρ p) (top : ∀ p, ‖p‖ = 1 → ρ p ≤ 1)
    (hn : ∀ p, 0 ≤ g p) (cap : ∀ p, ⟪v,p⟫_ℝ ≤ A*ρ p)
    (bill : Allowance (bandCost ρ (fun p => max (⟪v,p⟫_ℝ - g p) 0) 1 q) D) :
    ∃ (f : PL) (C : ℝ), 0 < C ∧ f 0 ≤ 0 ∧
      (∃ M : Mask, Nonempty M.Y ∧ Fits q M v C ∧ ∀ P, M.profile P ≤ f P - δ) ∧
      Allowance (fun p => max (f p - g p) 0) (D + 4*((q:ℝ)+2)*δ) := by
  let h := δ/(A+δ)
  have hh : 0 < h := div_pos hd (add_pos ha hd)
  let L := 1+h
  have hl : 0 < L := by unfold L; positivity
  let B := q*(1+2*h)
  let K := 2*A+(A+δ)/h
  have hk : A < K := by unfold K; linarith only [ha,div_pos (add_pos ha hd) hh]
  have pos := ha.trans hk
  have fee : K*h = A*(1+2*h)+δ := by
    rw [show K=2*A+(A+δ)/h from rfl,add_mul,div_mul_cancel₀ _ hh.ne'];ring
  let f := Pair.pl ⟨v,δ⟩ + K • ((0 : PL) ⊓ ((ρ - PL.const L) ⊓ (PL.const (q*L)-ρ)))
  have form (p) : f p = ⟪v,p⟫_ℝ + δ + K*min 0 (min (ρ p-L) ((q:ℝ)*L-ρ p)) := rfl
  have off (p) (e : ρ p ≤ 1 ∨ B ≤ ρ p) : f p ≤ 0 := by
    rw [form]
    rcases e with h₁|h₂
    · have diff : min 0 (min (ρ p-L) (q*L-ρ p)) ≤ -h :=
        min_le_of_right_le (min_le_of_left_le (by unfold L;linarith))
      linarith only [mul_le_mul_of_nonneg_left diff pos.le,cap p,fee,
        mul_le_mul_of_nonneg_left h₁ ha.le,mul_pos ha hh]
    have diff := mul_le_mul_of_nonneg_left
      (min_le_of_right_le (min_le_right (ρ p-L) ((q:ℝ)*L-ρ p)) :
        min 0 (min (ρ p-L) (q*L-ρ p)) ≤ q*L-ρ p) pos.le
    have extra := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hk.le)
    unfold B at extra
    unfold L at diff ⊢
    linarith only [diff,extra,cap p,congrArg (fun x => (q:ℝ)*x) fee,
      mul_le_mul_of_nonneg_right hq.le hd.le]
  have h0 : ρ 0 = 0 := by simpa using hρ 0 le_rfl 0
  refine ⟨f,A*(q*L),by positivity,off 0 (.inl (by rw [h0]; exact zero_le_one)),
    concrete hq lev pos ha hl form,?_⟩
  obtain ⟨m,hc⟩ := (Pieces.pl ρ).admits
  have shape : Annulus ρ ρ m :=
    ⟨Pieces.pl ρ,Pieces.pl ρ,hc,hp,fun r hr => hρ r hr.le,fun r hr => hρ r hr.le,top⟩
  have upper : m ≤ 4 := by
    have e := circle.compare hc (circle.const 1) (fun x _ => top _ (point_one x))
    simpa using e.trans (by simpa using pi_le_four : π*1 ≤ 4)
  have hB : (q:ℝ) ≤ B := le_mul_of_one_le_right (by positivity) (by linarith)
  have rim := shape.trim (a:=1) (b:=1) (c:=(q:ℝ)) (d:=B) (s:=A+δ) (t:=A)
    shape zero_lt_one le_rfl hq.le hB (fun _ e => e) (by positivity) ha.le
    (fun p => mul_le_mul_of_nonneg_right (by linarith) (hp p))
  have fee : (A+δ) * log B - A * log q ≤ ((q:ℝ)+2)*δ := by
    unfold B
    rw [log_mul (by positivity) (by positivity)]
    have logh : log (1+2*h) ≤ 2*h := by simpa using log_le_sub_one_of_pos (show 0 < 1+2*h by positivity)
    have eq : h*(A+δ)=δ := div_mul_cancel₀ _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left logh (add_pos ha hd).le,eq,hd,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (zero_lt_one.trans hq)) hd.le]
  simp only [log_one,sub_zero,← mul_assoc,← sub_mul] at rim
  refine ((bill.add rim).mono (add_le_add le_rfl ?_)).weaken ?_
  · exact (mul_le_mul fee upper shape.mpos (by positivity)).trans_eq (by ring)
  intro p
  let d := fun p => max (⟪v,p⟫_ℝ - g p) 0
  change max (f p - g p) 0 ≤ bandCost ρ d 1 q p +
      ((A+δ)*bandCost ρ ρ 1 B p - A*bandCost ρ ρ 1 q p)
  have step : f p ≤ ⟪v,p⟫_ℝ + δ :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos.le (min_le_left _ _))
  by_cases e : p ∈ ρ ⁻¹' Icc 1 (q:ℝ)
  · have lp : 1 ≤ ρ p := e.1
    have e' : p ∈ ρ ⁻¹' Icc 1 B := ⟨lp,e.2.trans hB⟩
    unfold bandCost d
    rw [indicator_of_mem e,indicator_of_mem e',indicator_of_mem e]
    have hδ := le_mul_of_one_le_right hd.le lp
    refine max_le ?_ ?_ <;> linarith only [step,hδ,hd,le_max_left (⟪v,p⟫_ℝ-g p) 0,
      le_max_right (⟪v,p⟫_ℝ-g p) 0]
  unfold bandCost
  rw [indicator_of_notMem e,indicator_of_notMem e,mul_zero,sub_zero,zero_add]
  by_cases u : p ∈ ρ ⁻¹' Icc 1 B
  · rw [indicator_of_mem u]
    refine max_le ?_ (mul_nonneg (add_pos ha hd).le (hp p))
    linarith only [step,cap p,hn p,le_mul_of_one_le_right hd.le (show 1 ≤ ρ p from u.1)]
  rw [indicator_of_notMem u,mul_zero]
  have e' : ρ p ≤ 1 ∨ B ≤ ρ p := by
    contrapose! u
    exact ⟨u.1.le,u.2.le⟩
  exact max_le (sub_nonpos.mpr ((off p e').trans (hn p))) le_rfl

end ArcCost
end
