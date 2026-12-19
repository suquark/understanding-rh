module
public import RH.Digits.Residues.Propagation.UPath
public import RH.Geometry.Reflection.Probes.Model
public import RH.Geometry.Integration.Quote
import all RH.Geometry.Reflection.Probes.Increment
import RH.Coefficients.Bose.TapPL
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}

variable {T : View Plane E} {X : Batch q E} {f : PL} {g : PL}
/-- All the requested readings use the original table. Extending it to
read another signal leaves the previous readings available. -/
private theorem replay_band {κ : Type} [Finite κ] {x : E → κ → ZMod q} {k : κ → ℕ}
    (hx : ∀ a, Rule T X (k a) (MvPolynomial.C (fun e => x e a)) g)
    {ε δ : ℝ} (he : 0 ≤ ε) (small : ∀ a, k a * ε < δ)
    {I : Type} (W : Bose (ZMod q) E I) (hW : Based T X W ε) :
    ∃ (I' : Type) (V : Bose (ZMod q) E I') (e : I → I'),
      Future W V e ∧ ∀ a, Reach V (Signal.C (fun e => x e a)) g δ := by
  let := Fintype.ofFinite κ
  suffices run : ∀ s : Finset κ, ∃ (I' : Type) (V : Bose (ZMod q) E I') (e : I → I'),
      Future W V e ∧ ∀ a ∈ s, Reach V (Signal.C (fun e => x e a)) g δ by
    simpa using run Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,W,_,.refl _,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨_,U,e,hu,reads⟩ := ih
    obtain ⟨_,V,d,hv,new⟩ := Replay.weighted (hx a) he (small a) U (hW.future hu)
    refine ⟨_,V,_,hu.trans hv,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact new
    · simpa only [Signal.rename_C] using (reads _ old).rename hv.embeds

private theorem world_bound {t : ℝ} (ht : 0 < t)
    {I α : Type} [Finite I] [Finite α]
    {V : Bose (ZMod q) E I} {m : α → Mask} {y : α → E → ZMod q}
    {δ ε : ℝ} (h : ε < δ)
    (head : f 0 ≤ g 0)
    {d : ℝ} (budget : ArcCost.Allowance (fun P => max (f P - g P) 0) d)
    (hV : Based T X V ε)
    {κ : Type} [Finite κ] (x : E → κ → ZMod q)
    (hx : ∀ j, Reach V (Signal.C (fun e => x e j)) g ε)
    (F : α → PL) (source : ∀ i, (y i,F i) ∈ X ∪ singleBand x f)
    (below : ∀ i P, (m i).profile P ≤ F i P - δ) :
    measured (meter J t E) V m (fun i ↦ Signal.C (y i)) t ≤
      (meter J t E).run V + value G (Nat.card κ * d) := by
  let b (P : Plane) := max (f P - g P) 0
  have hb0 (P) : 0 ≤ b P := le_max_right ..
  -- Every old source is free, even if it has the same signal as the new one.
  -- A single upper bound f - δ covers every use of the new source.
  let u := g - PL.const ε
  have hr (j) : V.Read (Signal.C (fun e => x e j)) u := lower_read (hx j)
  let D := f - PL.const δ
  have gap : D 0 < u 0 := by
    change f 0 - δ < g 0 - ε
    linarith only [head,h]
  have paid := ArcCost.radial_excess ht budget hb0 gap (fun P => by
    change f P - δ ≤ g P - ε + max (f P - g P) 0
    linarith only [le_max_left (f P - g P) 0,h])
  refine (by_band J V m (fun i => Signal.C (y i)) ht (fun j => Signal.C (fun e => x e j)) u D gap hr ?_).trans
    (add_le_add_right (value_le (mul_le_mul_of_nonneg_left paid (Nat.cast_nonneg _))) _)
  intro i
  rcases source i with old | ⟨j,eq⟩
  · have rr : V.Read (Signal.C (y i)) (F i - PL.const ε) := lower_read (hV.reach _ old)
    have margin (P) : (m i).profile P < (F i - PL.const ε) P :=
      (below i P).trans_lt (sub_lt_sub_left h _)
    exact .inl ⟨_,rr,margin 0,fun P => (margin P).le⟩
  · obtain ⟨hy,hf'⟩ := Prod.mk.inj eq.symm
    exact .inr ⟨j,congrArg _ hy,fun P => (below i P).trans_eq (by rw [hf']; rfl)⟩

variable {J}

theorem extend_band (hX : X.Finite)
    {κ : Type} [Finite κ] (x : E → κ → ZMod q) (head : f 0 ≤ g 0)
    (hx : ∀ a, ∃ n, Rule T X n (MvPolynomial.C (fun e => x e a)) g)
    {c : Ω → ℝ} {d : ℝ} (budget : ArcCost.Allowance (fun P => max (f P - g P) 0) d)
    (hc : bound J T X c) :
    bound J T (X ∪ singleBand x f) (fun u => c u + Nat.card κ * d) := by
  intro t ht α _ m y F δ hδ source below
  choose k hk using hx
  let := Fintype.ofFinite κ
  let K := ∑ j, k j
  let ε := δ / (2 * (K + 1 : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have hstrict (j) : k j * ε < δ / 2 := by
    have hkj : k j ≤ K := Finset.single_le_sum (f:=k) (by intros; omega) (Finset.mem_univ j)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkj) hε.le) ?_
    dsimp [ε]
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hδ]

  let := hX.fintype
  let z (i : ↥X) := i.val.1
  let F₀ (i : ↥X) := i.val.2
  have listed (i : ↥X) : (z i,F₀ i) ∈ X := i.property
  have hd := lt_min hε (half_pos hδ)
  obtain ⟨n,hi,lo⟩ := stage_spec F₀ hd
  let W := T.maskBose n z
  have hW : Based T X W (min ε (δ/2)) := by
    refine ⟨le_rfl, fun w hw => ?_⟩
    let i : ↥X := ⟨w,hw⟩
    exact Reach.genuine (T.read_maskBose n z i) hd.le
      (fun P => sub_le_iff_le_add.mp (lo i P))
  obtain ⟨I, V, e, he, hr⟩ := replay_band hk hε.le hstrict W (hW.relax (min_le_left ..))
  have hV := (hW.future he).relax (min_le_right ..)
  have : Finite I := he.finite
  have hworld : measured (meter J t E) W m (fun i => Signal.C (y i)) t ≤
      (meter J t E).run W + value G (Nat.card κ * d) := by
    have hh := carry J he ht m (fun i => Signal.C (y i)) (b:=Nat.card κ*d) (by
      simp only [Signal.rename_C]
      exact world_bound (g:=g) J ht (half_lt_self hδ) head budget hV x hr F source below)
    simpa only [add_zero] using hh
  have hp : count J T m y t ≤ count J T n z t + value G (Nat.card κ * d) := by
    refine compare J (Bose.empty (ZMod q) T) m _ ht n _ ?_
    simpa only [Signal.rename_C] using! hworld
  have paid := add_le_add_left (hc ht n z F₀ (half_pos hd) listed hi) (value G (Nat.card κ * d))
  rw [add_value] at paid
  exact hp.trans paid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
