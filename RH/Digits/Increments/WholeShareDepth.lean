import RH.Digits.Depth.BinaryDepth
import RH.Geometry.Width.Axis
/-! Pull a depth derivation to a larger assignment. The same formal
split is used in every occurrence. Adding the carry and subtracting
the upper digit uses two existing observations at fixed sites. -/

noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Probes
open MvPolynomial (C X)
open scoped RealInnerProductSpace

namespace UniformDigits.Whole.Endpoint

variable {E F : Type} {V : View Plane E} {W : View Plane F}
    {A : Batch 2 E} {B : Batch 2 F} {g : F → E}

private def pullFork (g : F → E) (s : Fork 2 E) : Fork 2 F :=
  ⟨s.x ∘ g, s.f, s.l, s.r, s.disj⟩

private def pullForm (g : F → E) : Form 2 E →ₐ[ZMod 2] Form 2 F :=
  let c : (E → ZMod 2) →ₐ[ZMod 2] (F → ZMod 2) :=
    AlgHom.pi fun i => Pi.evalAlgHom (ZMod 2) _ (g i)
  MvPolynomial.aevalTower ((IsScalarTower.toAlgHom (ZMod 2) _ (Form 2 F)).comp c)
    (fun s => X (pullFork g s))

private theorem pull_C (g : F → E) (x : E → ZMod 2) : pullForm g (C x) = C (x ∘ g) := by
  rw [pullForm, MvPolynomial.aevalTower_C]
  rfl

private theorem pull_X (g : F → E) (s : Fork 2 E) : pullForm g (X s) = X (pullFork g s) := by
  rw [pullForm, MvPolynomial.aevalTower_X]

private theorem pull_rule (hv : V.comap g ≤ W.center)
    (hb : ∀ {x f}, (x, f) ∈ A → Rule W B 1 (C (x ∘ g)) f)
    {m : ℕ} {u : Form 2 E} {f : Plane → ℝ} (h : Rule V A m u f) :
    Rule W B m (pullForm g u) f := by
  induction h with
  | request a => rw [pull_C]; exact hb a
  | holds a => rw [pull_C]; exact .holds (a.pull_center hv)
  | zero f => rw [map_zero]; exact .zero f
  | base x => rw [pull_C]; exact .base _
  | indet s => rw [pull_X]; exact .indet _
  | mono _ h ih => exact .mono ih h
  | sup _ _ hu hv => exact .sup hu hv
  | add _ _ hu hv => rw [map_add]; exact .add hu hv
  | smul _ c ih => rw [map_smul]; exact .smul ih c
  | mul _ _ h hu hv => rw [map_mul]; exact .mul hu hv h
  | pow _ i ih => rw [map_pow]; exact .pow ih i
  | left s _ ih =>
    rw [pull_C] at ih
    rw [pull_X]
    exact .left (pullFork g s) ih
  | right s _ ih =>
    rw [pull_C] at ih
    rw [map_sub, pull_C, pull_X]
    exact .right (pullFork g s) ih

variable [Nonempty E] {n : ℕ} {Y z b : E → Fin n → ZMod 2}
    {xProfile wave paidDepth : PL} {γ plus : ℝ}

private theorem pull_has [Nonempty F] (hv : V.comap g ≤ W.center)
    (hb : ∀ {x f}, (x,f) ∈ A → (x ∘ g,f) ∈ B)
    {x : E → ZMod 2} {f : Plane → ℝ}
    (h : (paperDepth V A).Has ((paperDepth V A).ι x) f) :
    (paperDepth W B).Has ((paperDepth W B).ι (x ∘ g)) f := by
  obtain ⟨m, hm⟩ := h
  change Rule V A m (C x) f at hm
  have ht := pull_rule hv (fun h => .request (hb h)) hm
  rw [pull_C] at ht
  exact ⟨m, ht⟩

omit [Nonempty E] in
private theorem pull_band {x : E → ZMod 2} {f p : PL}
    (h : (x, f) ∈ singleBand Y p) : (x ∘ g, f) ∈ singleBand (Y ∘ g) p := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
  exact singleBand_mem _ _ i

theorem cert_pull [Nonempty F]
    (cert : BinaryDepth.Certificates V Y z b xProfile wave paidDepth γ plus)
    (hv : V.comap g ≤ W.center) :
    BinaryDepth.Certificates W (Y ∘ g) (z ∘ g) (b ∘ g)
      xProfile wave paidDepth γ plus := by
  constructor
  · exact fun i => pull_has hv (fun h => pull_band h) (cert.free i)
  · exact fun i => pull_has hv (fun h => h.imp (fun a => pull_band a) (fun a => pull_band a))
      (cert.pay i)

omit [Nonempty E] in
/-- The carry and the upper digit can be used at both output depths.
Neither spends any of the request allowance. -/
private theorem shift_rule {c d : F → ZMod 2} {u : Plane}
    (hc : W.center.Holds (plus • axis) c) (hd : W.center.Holds u d)
    (hγ : 0 ≤ γ) (hp : γ ≤ plus) (top : plus ≤ 1)
    (hw : ∀ P : Plane, wave P ≤ max (P 0) 0)
    (hu : ∀ P : Plane, wave P ≤ max ⟪u,P⟫ 0) :
    Rule W B 0 (C (c - d)) (γ • wave : PL) := by
  have left : Rule W B 0 (C c) (γ • wave : PL) := by
    refine Rule.mono (Rule.sup (Rule.holds hc) (Rule.base c)) ?_
    intro P
    rw [PL.smul_apply,real_inner_smul_left,axis_inner]
    simpa only [mul_max_of_nonneg _ _ (hγ.trans hp),mul_zero,Pi.zero_apply] using
      (mul_le_mul_of_nonneg_left (hw P) hγ).trans
        (mul_le_mul_of_nonneg_right hp (le_max_right _ _))
  have right : Rule W B 0 (C d) (γ • wave : PL) := by
    refine Rule.mono (Rule.sup (Rule.holds hd) (Rule.base d)) ?_
    intro P
    rw [PL.smul_apply]
    exact (mul_le_mul_of_nonneg_left (hu P) hγ).trans
      (mul_le_of_le_one_left (le_max_right _ _) (hp.trans top))
  have diff := Rule.add left (right.smul (-1))
  simpa only [min_self,max_self,neg_one_smul,← sub_eq_add_neg,← map_sub] using diff

/-- The new output is carry plus the selected parity minus the upper digit.
In the reverse direction subtract the same correction. -/
theorem cert_carry [Nonempty F] (cert : BinaryDepth.Certificates V Y z b
      xProfile wave paidDepth γ plus)
    (hv : V.comap g ≤ W.center) {c d : F → Fin n → ZMod 2} {u : Plane}
    (hc : W.center.Holds (plus • axis) c) (hd : W.center.Holds u d)
    (hγ : 0 ≤ γ) (hp : γ ≤ plus) (top : plus ≤ 1)
    (hw : ∀ P : Plane, wave P ≤ max (P 0) 0)
    (hu : ∀ P : Plane, wave P ≤ max ⟪u,P⟫ 0) :
    BinaryDepth.Certificates W (Y ∘ g) (fun e => c e + z (g e) - d e) (b ∘ g)
      xProfile wave paidDepth γ plus := by
  let X := singleBand (Y ∘ g) xProfile
  let Z := singleBand (fun e => c e + z (g e) - d e) (plus • wave)
  have shift {B : Batch 2 F} {t : ℝ} (i : Fin n) (h : 0 ≤ t) (h' : t ≤ plus) :
      Rule W B 0 (C ((fun e => c e i) - fun e => d e i)) (t • wave : PL) :=
    shift_rule (hc.map (fun v => v i)) (hd.map (fun v => v i)) h h' top hw hu
  constructor
  · intro i
    obtain ⟨m, hm⟩ := cert.free i
    have r := pull_rule (B := X) hv (fun h => .request (pull_band h)) hm
    change Rule W X m (pullForm g (C (fun e => z e i))) _ at r
    rw [pull_C] at r
    have a := Rule.add (shift i hγ hp) r
    rw [← map_add] at a
    refine ⟨max 0 m, ?_⟩
    have eq : ((fun e => c e i) - (fun e => d e i)) + ((fun e => z e i) ∘ g) =
        (fun e => (c e + z (g e) - d e) i) := by
      funext e
      simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,sub_add_eq_add_sub]
    rw [eq] at a
    change Rule W X (max 0 m) (C (fun e => (c e + z (g e) - d e) i)) _
    simpa only [min_self] using a
  · intro i
    obtain ⟨m, hm⟩ := cert.pay i
    have aux : ∀ {x f}, (x,f) ∈ singleBand Y xProfile ∪ singleBand z (plus • wave) →
        Rule W (X ∪ Z) 1 (C (x ∘ g)) f := by
      rintro x f (h | ⟨l,hl⟩)
      · exact Rule.request (Or.inl (pull_band h))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hl
      have a : Rule W (X ∪ Z) 1 (C (fun e => (c e + z (g e) - d e) l)) (plus • wave : PL) :=
        Rule.request (Or.inr (singleBand_mem _ _ l))
      have r := Rule.add a ((shift l (hγ.trans hp) le_rfl).smul (-1))
      rw [neg_one_smul, ← sub_eq_add_neg, ← map_sub] at r
      have eq : (fun e => (c e + z (g e) - d e) l) - ((fun e => c e l) - fun e => d e l) =
          ((fun e => z e l) ∘ g) := by
        funext e
        simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply]
        abel
      simpa only [eq,min_self,Nat.max_zero] using r
    have q := pull_rule hv aux hm
    change Rule W (X ∪ Z) m (pullForm g (C (fun e => b e i))) _ at q
    rw [pull_C] at q
    exact ⟨m,q⟩

end UniformDigits.Whole.Endpoint
