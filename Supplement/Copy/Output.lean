module
public import Supplement.Copy.Criterion

/-! The requested value need not be additive. Its entire orbit under translations records the quotient by its periods. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open UniformDigits.Line Finset Filter Real
open scoped Classical RealInnerProductSpace
namespace LineCriterion

variable {I E A B : Type} [Fintype I] [Finite E] [Finite A]
    [AddCommGroup E] [AddCommGroup A]
    {p : I → Plane} {f : I → E →+ A} {d : Plane} {z : E → B}
variable {Ω : Type*} {μ : Filter Ω} {k : Type} [Field k] {J : Ice μ k}

def periods (z : E → B) : AddSubgroup E where
  carrier := {h | ∀ x, z (x+h) = z x}
  zero_mem' := fun x => by simp
  add_mem' := by
    intro a b h g x
    rw [← add_assoc,g,h]
  neg_mem' := by
    intro a h x
    simpa using (h (x + -a)).symm

def orbit (z : E → B) : E →+ E ⧸ periods z := QuotientAddGroup.mk' _

omit [Finite E] in
lemma orbit_eq (z : E → B) (x y : E) :
    orbit z x = orbit z y ↔ ∀ a, z (a+x) = z (a+y) := by
  change QuotientAddGroup.mk (s:=periods z) x = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq]
  constructor
  · intro h a
    have eq := h (a+x)
    simpa [← add_assoc] using eq.symm
  · intro h a
    simpa [add_assoc] using (h (a + -x)).symm

omit [Finite A] in
lemma translate (h : Known J (table p f) d z) (a : E) :
    Known J (table p f) d (fun x => z (a+x)) := by
  let V := table p f
  let σ := Equiv.addLeft a
  have same : V.comap σ.symm = V := by
    ext b x y
    change (∀ i, b = p i → f i (σ.symm x) = f i (σ.symm y)) ↔
      (∀ i, b = p i → f i x = f i y)
    simp [σ]
  intro W le n hn
  have le' : V ≤ W.comap σ.symm := same ▸ View.comap_mono le σ.symm
  have obs : (W.comap σ.symm ⊔ View.copy d z) =
      (W ⊔ View.copy d (fun x => z (a+x))).comap σ.symm := by
    ext b x y
    change W.rel b _ _ ∧ (b = d → z x = z y) ↔
      W.rel b (σ.symm x) (σ.symm y) ∧ (b = d → z (σ (σ.symm x)) = z (σ (σ.symm y)))
    simp
  filter_upwards [h _ le' n hn,
    J.center_comap (W ⊔ View.copy d (fun x => z (a+x))) σ.symm σ.symm.surjective,
    J.center_comap W σ.symm σ.symm.surjective] with u a' b c
  rwa [obs,b,c] at a'

omit [Finite A] in
lemma orbit_free : Known J (table p f) d (orbit z) ↔ Known J (table p f) d z := by
  constructor
  · intro h W l b hb
    have le : View.copy d z ≤ View.copy d (orbit z) := by
      intro t x y a he
      simpa using (orbit_eq z x y).mp (a he) 0
    filter_upwards [h W l b hb,J.center_mono (sup_le_sup_left le W)] with _ e a
    exact a.trans e
  · intro h W l b hb
    let := Fintype.ofFinite E
    let L (a : E) := View.copy d (fun x => z (a+x))
    have all : Free J (table p f) (View.join L) :=
      Free.join (fun a => translate h a)
    have le : View.copy d (orbit z) ≤ View.join L :=
      fun _ x y e he => (orbit_eq z x y).mpr (fun a => e a he)
    filter_upwards [all W l b hb,J.center_mono (sup_le_sup_left le W)] with _ e a
    exact a.trans e

/-- Changing any two inputs with different outputs must change data
at sites spanning the destination together with O. -/
theorem arbitrary_output [μ.NeBot] (J : Ice μ k) :
    Known J (table p f) d z ↔
    ∀ x y, z x ≠ z y → d ∈ Cell.hull (changed p f (y-x)) := by
  rw [←orbit_free,iff_hull]
  constructor
  · intro h x y ne
    apply h (y-x)
    intro zero
    rw [map_sub,sub_eq_zero] at zero
    exact ne (by simpa using (orbit_eq z y x).mp zero 0 |>.symm)
  · intro h e he
    have ne : ¬∀ a, z (a+e) = z (a+0) := by
      intro H
      exact he (((orbit_eq z e 0).mpr H).trans (map_zero _))
    obtain ⟨a,u⟩ := not_forall.mp ne
    simpa using h (a+0) (a+e) (Ne.symm u)

/-- Appendix C. Only comparisons between distinct outputs matter. The
auxiliary central index may repeat assignments, and the extension in
'Known' may keep any additional site records. -/
theorem copy_criterion [μ.NeBot] (J : Ice μ k) :
    (∀ (F : Type) [Finite F] [Nonempty F] (a : F → E),
      Known J ((table p f).comap a) d (z ∘ a)) ↔
    ∀ x y, z x ≠ z y →
      d ∈ convexHull ℝ (insert 0 (p '' {i | f i x ≠ f i y})) := by
  have sites (x y : E) :
      (changed p f (y-x) : Set Plane) = p '' {i | f i x ≠ f i y} := by
    ext u
    simp only [changed,coe_image,coe_filter,mem_univ,true_and,map_sub,ne_eq,sub_eq_zero,ne_comm]
  have eq : (Known J (table p f) d z) ↔
      ∀ x y, z x ≠ z y →
        d ∈ convexHull ℝ (insert 0 (p '' {i | f i x ≠ f i y})) := by
    rw [arbitrary_output J]
    simp_rw [← sites]
    rfl
  refine Iff.intro (fun h => eq.mp (h E id)) ?_
  intro h F _ _ a
  have pass := (iff_test J).mp (orbit_free.mpr (eq.mpr h))
  have q := along_map J a pass
  intro W l b hb
  have le : View.copy d (z ∘ a) ≤ View.copy d (fun x => orbit z (a x)) := by
    intro u x y t at_d
    simpa using (orbit_eq z (a x) (a y)).mp (t at_d) 0
  filter_upwards [q W l b hb,J.center_mono (sup_le_sup_left le W)] with _ e k
  exact k.trans e

end LineCriterion
end
