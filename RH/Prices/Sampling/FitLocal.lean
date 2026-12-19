module
public import RH.Tensor.Comparison.ProofTree
public import RH.Prices.Places.Correction.WApply
public import RH.Tensor.Cost.Labels
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit
variable {K S : Type} [Field K] {Ω : Type*}

open Menu

def read (n : ℕ) (a : Menu K S → ℕ) (w : Obj K S) : ℝ :=
  if h : w ≠ 0 then (a (single w h) : ℝ)/((n:ℝ)+1) else 0

lemma amount {w : Obj K S} (hw : w ≠ 0) (n : ℕ) (a : Menu K S → ℕ) :
    read n a w = (a (single w hw) : ℝ)/((n:ℝ)+1) := dite_eq_left hw

variable {G : Filter Ω} {p : Ω → Obj K S → ℝ}

/-- Each finite family of requested comparisons holds on one and the same
row. A row need never be correct on all tensors. -/
structure Sheet (G : Filter Ω) (p : Ω → Obj K S → ℝ) : Prop where
  zero : ∀ᶠ u in G, p u 0 = 0
  nonneg (x) : ∀ᶠ u in G, 0 ≤ p u x
  mul {x y} : x ≠ 0 → y ≠ 0 → ∀ᶠ u in G, p u (x*y) = p u x + p u y
  tx {x} {m : Menu K S} (hx : x ≠ 0) :
    Cert (single x hx) m → ∀ᶠ u in G, ∃ y ∈ m, p u x ≤ p u y

namespace Sheet
variable (h : Sheet G p)
include h

lemma res {x y : Obj K S} (a : x.Res y) : ∀ᶠ u in G, p u y ≤ p u x := by
  by_cases hy : y = 0
  · subst y
    filter_upwards [h.zero,h.nonneg x] with u z e
    rwa [z]
  have e := h.tx hy (m:=single x (a.ne hy))
    (Cert.localMap (by intro b hb; rw [show b = y from hb]; exact ⟨_,rfl,a⟩))
  filter_upwards [e] with _ r
  obtain ⟨w,hw,b⟩ := r
  rwa [← show w = x from hw]

lemma one : ∀ᶠ u in G, p u 1 = 0 := by
  filter_upwards [h.mul one_ne_zero one_ne_zero] with _ H
  simp only [one_mul] at H
  linarith only [H]

lemma pow (x : Obj K S) (n : ℕ) : ∀ᶠ u in G, p u (x^n) = n * p u x := by
  induction n with
  | zero => simpa using h.one
  | succ n ih =>
    by_cases a : x = 0
    · subst x
      filter_upwards [h.zero] with _ z
      simp [z]
    filter_upwards [ih,h.mul (pow_ne_zero n a) a] with _ k e
    rw [pow_succ,e,k,Nat.cast_succ,add_mul,one_mul]

theorem mapped : Sheet (Filter.map p G) id where
  zero := eventually_map.mpr h.zero
  nonneg x := eventually_map.mpr (h.nonneg x)
  mul hx hy := eventually_map.mpr (h.mul hx hy)
  tx hx a := eventually_map.mpr (h.tx hx a)

lemma covers [Finite S] {c : ℝ} (b : ∀ᶠ u in G, p u (coin K S) ≤ c) (x : Obj K S) :
    ∀ᶠ u in G, p u x ∈ Set.Icc 0 ((coinBits x : ℝ)*c) := by
  filter_upwards [h.nonneg x,h.res (coin_fits x),h.pow (coin K S) (coinBits x),b] with u z a r k
  exact ⟨z,a.trans (r.trans_le (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _)))⟩

end Sheet

/-- Exact arithmetic on a finite list follows from arbitrary accuracy
on that list. The correction is a finite elimination of linear inequalities. -/
theorem correct
    (zero : ∀ᶠ u in G, p u 0 = 0)
    (nn : ∀ x, ∀ᶠ u in G, 0 ≤ p u x)
    (m : ∀ {x y}, x ≠ 0 → y ≠ 0 → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ u in G, |p u (x*y) - (p u x + p u y)| ≤ δ)
    (s : ∀ {x} {t : Menu K S} (hx : x ≠ 0), Cert (single x hx) t →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, ∃ y ∈ t, p u x ≤ p u y + δ) :
    Sheet (closeRows G p) Prod.snd where
  zero := (settled G p).coe _ _ (by
    intro d hd
    filter_upwards [over.eventually zero,close hd] with z he hz
    simpa [he] using hz 0)
  nonneg x := (settled G p).le (f:=.fixed 0) (g:=.var x) (by
    intro d hd
    filter_upwards [over.eventually (nn x),close hd] with z he hz
    exact he.trans (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hz x)).2))
  mul {x y} hx hy := (settled G p).addition _ _ _ (by
    intro d hd
    have e : 0 < d/4 := by positivity
    filter_upwards [over.eventually (m hx hy _ e),close e] with z he hz
    have a := abs_le.mp (hz x)
    have b := abs_le.mp (hz y)
    have c := abs_le.mp (hz (x*y))
    rw [abs_le] at he ⊢
    constructor <;> linarith)
  tx {x t} hx c := by
    let rows := t.finite.toFinset
    let line (y : Obj K S) := (Line.var x).sub (.var y)
    let r : Choice (Obj K S) := rows.image (fun y => {line y})
    have e (q : Obj K S → ℝ) (d : ℝ) :
        Accept r q d ↔ ∃ y ∈ t, q x ≤ q y + d := by
      simp [Accept,r,rows,Fits,line,add_comm]
    have v : Valid G p r := fun d hd => (s hx c d hd).mono fun _ ok => (e ..).mpr ok
    filter_upwards [holds v] with z hz
    simpa only [add_zero] using (e ..).mp hz

end ShortFit
end
