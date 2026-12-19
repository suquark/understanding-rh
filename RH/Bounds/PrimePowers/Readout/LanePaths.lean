module
import RH.Prices.Views.Basic
public import RH.Bounds.PrimePowers.Gain.Path
public import RH.Coefficients.Phase.Basic
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Digits.Comparison.Frame
public import RH.Bounds.PrimePowers.Sensors.Holds
/-!
# Certify the individual digits before assembling their sum

Precomposition changes the label of each signal but leaves the formal tests
on the digit alphabet. The second digit can start in the system obtained
after the first digit. Both use exactly the input certificates they request.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor

variable {R A E L : Type} [CommRing R] {n p m : ℕ} {r : A → R}
    {V : View Plane E} {W : View Plane L} {S : Sensors A E} {J : Sensors A L}
    {D : Set Plane} {b : Plane → ℝ} {x y : Fin n → E → R}

/-- One depth per digit works under every substitution of its states. -/
def Plan (V : View Plane E) (S : Sensors A E) (r : A → R) (p m : ℕ)
    (D : Set Plane) (b : Plane → ℝ) (x : Fin n → E → R) : Prop :=
  ∀ {M X : Type} [Finite M] (c : M → E) (T : Bose R M X), V.comap c ≤ T.label.center →
    (∀ j : S.I, T.Tag p 1 (Signal.C (r ∘ S.z j ∘ c)) ((S.tent j).mask.profile.rescale p)) →
    ∀ ε > (0 : ℝ), ∃ (Y : Type) (U : Bose R M Y) (e : X → Y), T.Path U e ε ∧
      ∀ j, ∃ f, U.Tag p m (Signal.C (x j ∘ c)) f ∧ ∀ w ∈ D, b w ≤ f w

namespace Plan
theorem pull (hx : Plan V S r p m D b x) (a : L → E) (hv : V.comap a ≤ W.center)
    (hz : ∀ j : S.I, J.Has (S.z j ∘ a) (S.tent j)) :
    Plan W J r p m D b (fun j => x j ∘ a) := by
  intro M X _ c T sub given ε he
  have h : (W.comap c).center ≤ T.label.center :=
    (View.center_mono sub).trans_eq (View.center_center _)
  refine hx (a ∘ c) T ((View.comap_mono hv c).trans ((W.comap_center_le c).trans h)) ?_ ε he
  intro j
  obtain ⟨i,hi,ht⟩ := hz j
  have ok := given i
  rw [hi,ht] at ok
  exact ok

/-- Run the second calculation in the first extension. One equal share
is reserved for each digit and one for the empty start. -/
theorem add (previous : ℕ) (hx : Plan V S r p m D b x) (hy : Plan V S r p m D b y) :
    Plan V S r p m D b (x+y) := by
  intro M X _ c T sub given ε he
  let part := ε / ((previous : ℝ)+2)
  have hp : 0 < part := by unfold part; positivity
  have split : ((previous : ℝ)+1)*part + part = ε := by
    rw [← add_one_mul,add_assoc,one_add_one_eq_two]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨U,A,u,first,rows⟩ := hx c T sub given _ (mul_pos
    (show 0 < (previous : ℝ)+1 by positivity) hp)
  obtain ⟨Z,C,v,second,cols⟩ := hy c A (sub.trans first.embeds.label)
    (fun j => by simpa using first.embeds.tag (given j)) part hp
  refine ⟨Z,C,v ∘ u,?_,fun j => ?_⟩
  · simpa only [split] using first.trans second
  obtain ⟨a,ta,ha⟩ := rows j
  obtain ⟨b,tb,hb⟩ := cols j
  have t := second.embeds.tag ta
  rw [Signal.rename_C] at t
  refine ⟨a ⊓ b,?_,fun w hw => ?_⟩
  · change C.Tag p m (Signal.C ((x j ∘ c) + (y j ∘ c))) _
    rw [map_add]
    exact t.add tb
  · rw [PL.inf_apply]
    exact le_min (ha w hw) (hb w hw)

end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Plan
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {R L X : Type} [CommRing R] [Finite L] {m n p : ℕ}
    {V : View Plane L} {U : Bose R L X}
    {D : Set Plane} {F : ReadFrame}

def aim (w : Plane) : ℝ := 3/4 * w 0

def narrow (D : Set Plane) : Set Plane :=
  {w | w ∈ D ∧ (w 0)⁻¹ • w ∈ aperturePlus}

lemma holder (U : Bose R L X) (z : L → R) (a : Finset Plane)
    (h : ∀ u ∈ a, U.label.center.Holds u z) :
    ∃ f, U.Read (Signal.C z) f ∧ ∀ u ∈ a, ∀ w : Plane, ⟪u,w⟫ ≤ f w := by
  classical
  induction a using Finset.induction_on with
  | empty => exact ⟨_,.tap (.center z),by simp⟩
  | @insert u a _ ih =>
    obtain ⟨f,hf,ha⟩ := ih (fun _ hp => h _ (Finset.mem_insert_of_mem hp))
    have tu : U.Taps (Signal.C z) ⟨u,0⟩ := .holds (h u (Finset.mem_insert_self ..))
    refine ⟨_,hf.sup (.tap tu),fun s hs w => ?_⟩
    rw [PL.sup_apply, Pair.pl_apply, Pair.mk_apply,add_zero]
    rcases Finset.mem_insert.mp hs with rfl|hs
    · exact le_max_right ..
    · exact le_max_of_le_left (ha _ hs _)

lemma placement (hr : F.Good) {w : Plane} (hw : 0 < w 0) :
    (∃ u ∈ F.anchors, aim w ≤ ⟪u,w⟫) ∨
    ((w 0)⁻¹ • w ∈ aperturePlus ∧ ∀ i, ∃ u ∈ F.shares i, aim w ≤ ⟪u,w⟫) := by
  let x : Plane := (w 0)⁻¹ • w
  have one : x 0 = 1 := by simp [x, hw.ne']
  have tr (u : Plane) (h : 3 / 4 < ⟪u,x⟫) : aim w ≤ ⟪u,w⟫ := by
    unfold x at h
    rw [real_inner_smul_right, inv_mul_eq_div, lt_div_iff₀ hw] at h
    exact h.le
  rcases hr.placement x one with ⟨u,hu,h⟩|⟨hy,h⟩
  · exact .inl ⟨u,hu,tr u h⟩
  exact .inr ⟨hy,fun i => (h i).imp fun u hz => ⟨hz.1,tr u hz.2⟩⟩

theorem finish (hr : F.Good) (pos : ∀ w ∈ D, 0 < w 0)
    (y : Fin n → L → R) (pieces : Fin n → Fin 3 → L → R)
    (ha : ∀ i u, u ∈ F.anchors → V.center.Holds u (y i))
    (hp : ∀ i j u, u ∈ F.shares j → V.center.Holds u (pieces i j))
    (incl : V.center ≤ U.label.center)
    (rows : ∀ i, ∃ f, U.Tag p m (Signal.C ((∑ j, pieces i j) - y i)) f ∧
      ∀ w ∈ narrow D, aim w ≤ f w) :
    ∀ i, ∃ f, U.Tag p m (Signal.C (y i)) f ∧ ∀ w ∈ D, aim w ≤ f w := by
  intro i
  obtain ⟨g,tg,high⟩ := rows i
  obtain ⟨f,hf,af⟩ := holder U (y i) F.anchors (fun u hu => (ha i u hu).mono incl)
  choose q hq aq using fun j =>
    holder U (pieces i j) (F.shares j) (fun u hu => (hp i j u hu).mono incl)
  let a := Finset.univ.inf' Finset.univ_nonempty q
  have tsum : U.Tag p m (Signal.C (∑ j, pieces i j)) a := by
    rw [map_sum]
    exact Bose.Tag.sum fun j hj =>
      (Bose.Tag.read (hq j)).mono (Finset.inf'_le q hj)
  have bound := tsum.sub tg
  rw [← map_sub,sub_sub_cancel] at bound
  refine ⟨_,(Bose.Tag.read hf).sup bound,fun w hw => ?_⟩
  rw [PL.sup_apply]
  rcases placement hr (pos w hw) with ⟨u,hu,h⟩|⟨hx,h⟩
  · exact le_max_of_le_left (h.trans (af u hu w))
  apply le_max_of_le_right
  rw [PL.inf_apply]
  refine le_min ?_ (high w ⟨hw,hx⟩)
  unfold a
  rw [PL.inf'_apply]
  refine Finset.le_inf' _ _ ?_
  intro j _
  obtain ⟨u,hu,le⟩ := h j
  exact le.trans (aq j u hu w)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Plan
