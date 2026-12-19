module
public import RH.Digits.Corrections.Geometry.ClockPitch

/-! One correction formula can be reused at every pitch. Its time
function depends only on the two integers q and k. The gates use the
axes and end cells computed from the individual pitch. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
open Fan Fan.IntegerPad Birth NumberField Realization

abbrev Tree (B k : ℕ) := Expr (Bin (4000*k)) (Letter B)

def compute (q : ℕ) {B k : ℕ} (angles : Angles) (e : Tree B k) :
    Pass ((Letter B → ℤ) × ℤ) ℤ :=
  final (divide B (angles.dirs q k)) e (angles.ends q k)

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
    {p : Params} {S : State} {γ : 𝓞 K} {η : ℝ}
    {U : ℕ} (hU : widthCoordCost K ≤ U) (hfield : (fieldCut K U:ℝ) ≤ Q p)
    (j : Job p γ S.E) {a : Angles}

def Correct (p : Params) (e : Tree p.B p.k) : Prop :=
  IsCorrection p (fun i => (tick p.q p.k i:ℝ)) e

include hU hfield in
theorem compute_ok (exactAngles : a.Exact j.toPitch.frame)
    (e : Tree p.B p.k) (he : Correct p e)
    (hη : 0 ≤ η) (hη' : η ≤ (p.B:ℝ)^402)
    (held : j.Held S.view) (small : j.Small η) :
    Pass.Exec (compute p.q a e) (starts (S:=S) j.letter j.y) (chartIntegral K)
      p.tol (fun T f r => (j.comap f).SuccessOn T.view η r) := by
  let g := Angles.sheet exactAngles
  have hf : IsCorrection p g.time e := by
    unfold Correct at he
    rw [Angles.time_ok exactAngles] at he
    exact he
  obtain ⟨hw,split⟩ := fan_ready hU hfield g.fan (a.dirs p.q p.k)
    (Angles.dirs_ok exactAngles) g.card_le
  have eval := evaluate split hf g.ends g.card_le hη hη' S j.letter j.y small.2 small.1
  unfold compute
  rw [Angles.ends_ok exactAngles]
  refine eval.weaken ?_
  intro T f r hr
  have hh := held.comap f f.map
  have peel := g.peel j.Ux.support_nonneg_apply j.wx
  have tr := hr.2
  rw [← show (j.comap f).letter = (fun l => j.letter l ∘ f) from funext (j.comap_letter f)] at tr
  exact ⟨hr.1, (j.comap f).tag_on exactAngles hw hf hh tr,
    (j.comap f).peel (fun _ i _ h h' => g.fan.unique h (g.fan.inside_subset_cover i h'))
      peel hw hf hh tr⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
end
