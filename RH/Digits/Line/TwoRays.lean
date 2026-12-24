module
public import RH.Digits.Line.Return
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Read a common sum at a point between two lists of summands. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Real
open scoped Classical RealInnerProductSpace
namespace UniformDigits.Line

open Schanuel TensorPrice Certified.Watch Direct
variable {k E F G : Type} [Field k] [Finite E] [Nonempty E]
  {V : View Plane E} {ν : Filter (Obj k Plane → ℝ)}
variable [AddCommGroup G] [Finite G] {ι κ : Type}

/-- The summand is held at some point of the closed ray starting at d. -/
def onRay (V : View Plane E) (d e : Plane) (x : E → G) :=
  ∃ t : ℝ, 0 ≤ t ∧ V.Holds (point d e t) x

/-- Only the extent of the ray depends on the chosen holdings. -/
theorem along (R : Width.Reading ν) (hv : V.Separates) {d e : Plane} {s : Finset ι} {x : ι → E → G}
    (hx : ∀ i ∈ s, onRay V d e (x i)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ W ≥ start V d G, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ u in ν, seat u (W ⊔ View.copy (point d e b) (total (∑ i ∈ s, x i))) ≤
        seat u W + dist d (point d e b) * log (Nat.card G) + δ := by
  choose! t ht h using hx
  let B := insert (0:ℝ) (s.image t)
  let b := B.max' (Finset.insert_nonempty ..)
  have hb : 0 ≤ b := Finset.le_max' B _ (Finset.mem_insert_self ..)
  refine ⟨b,hb,?_⟩
  intro W hw δ hd
  have w := (initial V d (G:=G)).mono hw
  have pull : V.comap (Prod.fst : E × G → E) ≤ W :=
    (show _ ≤ start V d G from le_sup_left).trans hw
  have eq : total (∑ i ∈ s, x i) = Prod.snd + ∑ i ∈ s, (x i ∘ Prod.fst) := by
    ext; simp only [total,Pi.add_apply,Finset.sum_apply,Function.comp_apply]
  rw [eq]
  exact partial_sum R ((live hv d).mono hw) d e t (fun i => x i ∘ Prod.fst) s w hb (fun i hi =>
    ⟨ht i hi,Finset.le_max' B _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t hi)),
      (h i hi).pull pull⟩) hd

lemma telescope {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (d e : Plane) :
    let A := point d e l
    let B := point d (-e) r
    dist d A + dist d B = dist A B := by
  intro A B
  have al := length hl d e
  have br := length hr d (-e)
  have ab := length (show -r ≤ l by linarith) d e
  rw [point_zero] at al br
  rw [norm_neg] at br
  have eq : point d e (-r) = B := by simp [B,point]
  rw [eq,dist_comm] at ab
  unfold A B at *
  linarith only [al,br,ab]


/-- Only the wire prices and interpolation are used. The old observations
may be spread among arbitrary sites and need not be present at the origin. -/
theorem onLine (R : Width.Reading ν) (hv : V.Separates)
    {d e : Plane} {s : Finset ι} {r : Finset κ}
    {x : ι → E → G} {y : κ → E → G}
    (hx : ∀ i ∈ s, onRay V d e (x i))
    (hy : ∀ j ∈ r, onRay V d (-e) (y j))
    (eq : ∑ i ∈ s, x i = ∑ j ∈ r, y j)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in ν, seat p (V ⊔ View.copy d (∑ i ∈ s, x i)) ≤ seat p V + δ := by
  obtain ⟨a,ha,f⟩ := along R hv hx
  obtain ⟨b,hb,g⟩ := along R hv hy
  rw [←eq] at g
  let z := ∑ i ∈ s, x i
  let W := start V d G
  let W' := W ⊔ View.copy (point d e a) (total z)
  have sm : 0 < δ/4 := by positivity
  filter_upwards [f W le_rfl _ sm, g W' le_sup_left _ sm,
    deduct R hv d e z ha hb sm, seat_prod R V _ hv (separated d d G),
    wire R d d G sm] with p f' g' endpts mul w
  rw [dist_self,zero_mul,sub_zero] at w
  rw [← telescope ha hb, add_mul] at endpts
  change seat p W = _ at mul
  change seat p W' ≤ _ at f'
  change seat p (both V d (point d e a) (point d (-e) b) z) ≤ _ at g'
  change seat p (V ⊔ View.copy d z) ≤ _
  linarith only [f',g',endpts,mul,(abs_le.mp w).2]

/-- The application to centred tables only needs the wire comparison. -/
theorem meet {Ω : Type*} {μ : Filter Ω} (J : Ice μ k)
    {d e : Plane} {s : Finset ι} {r : Finset κ}
    {x : ι → E → G} {y : κ → E → G}
    (hx : ∀ i ∈ s, onRay V.center d e (x i))
    (hy : ∀ j ∈ r, onRay V.center d (-e) (y j))
    (eq : ∑ i ∈ s, x i = ∑ j ∈ r, y j)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in μ, J.center (V ⊔ View.copy d (∑ i ∈ s, x i)) u ≤ J.center V u + δ := by
  filter_upwards [eventually_map.mp (onLine J.width_reading V.separates_center hx hy eq hd)]
    with u h
  rw [← View.center_sup_left] at h
  simpa only [← J.score_center, valueAt] using h

end UniformDigits.Line
end
