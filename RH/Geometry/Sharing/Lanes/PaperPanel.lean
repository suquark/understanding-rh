-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Demand.FiniteCosts
public import RH.Prices.Station.TrialBasic
public import RH.Prices.Views.Restrictions
public import RH.Geometry.Sharing.Bounds.PaperRateRow
public import RH.Coefficients.Bose.Press

/-! Compare families of readings by their finite tests. A proof of equality
provides finite lists in both directions, for every requested accuracy. -/
@[expose] public noncomputable section
open Filter
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {Ω : Type*} {α β γ : Type} {G : Filter Ω}
variable {A : α → Ω → ℝ} {B : β → Ω → ℝ} {C : γ → Ω → ℝ} {c d : ℝ}

structure Sheet (Ω : Type*) where
  ι : Type
  read : ι → Ω → ℝ

def Sheet.identify (G : Filter Ω) : Setoid (Sheet Ω) where
  r X Y := Costs G X.read Y.read 0 ∧ Costs G Y.read X.read 0
  iseqv := ⟨fun A => ⟨Costs.refl G A.read,Costs.refl G A.read⟩,
    fun h => ⟨h.2,h.1⟩,fun h k =>
      ⟨by simpa using h.1.trans k.1,by simpa using k.2.trans h.2⟩⟩

def Panel (G : Filter Ω) := Quotient (Sheet.identify G)

namespace Panel
def showRows (G : Filter Ω) (A : α → Ω → ℝ) : Panel G := Quotient.mk _ ⟨α,A⟩

theorem ind {m : Panel G → Prop}
    (f : ∀ (α : Type) (A : α → Ω → ℝ), m (showRows G A)) (x) : m x :=
  Quotient.inductionOn x (fun ⟨α,A⟩ => f α A)

instance : LE (Panel G) := ⟨Quotient.lift₂ (fun X Y => Costs G X.read Y.read 0)
  (by
    intro x y u v hx hy
    apply propext
    change Costs G x.read u.read 0 ∧ Costs G u.read x.read 0 at hx
    change Costs G y.read v.read 0 ∧ Costs G v.read y.read 0 at hy
    exact ⟨fun h => by simpa using hx.2.trans (h.trans hy.1),
      fun h => by simpa using hx.1.trans (h.trans hy.2)⟩)⟩

theorem le_rows : showRows G A ≤ showRows G B ↔ Costs G A B 0 := Iff.rfl

instance : PartialOrder (Panel G) where
  le_refl := ind (fun _ A => Costs.refl G A)
  le_trans := by
    refine ind ?_
    intro α A
    refine ind ?_
    intro β B
    refine ind ?_
    intro γ C
    rw [le_rows,le_rows,le_rows]
    exact fun h k => by simpa using h.trans k
  le_antisymm := by
    refine ind ?_
    intro α A
    refine ind ?_
    intro β B h k
    exact Quotient.sound (show (Sheet.identify G).r ⟨α,A⟩ ⟨β,B⟩ from ⟨h,k⟩)

def value (G : Filter Ω) (c : ℝ) := showRows G (fun _ : Unit => fun _ => c)

def join (a b : Sheet Ω) : Sheet Ω :=
  ⟨a.ι × b.ι,fun i u => a.read i.1 u + b.read i.2 u⟩

theorem join_le {X Y U V : Sheet Ω}
    (h : Costs G X.read U.read 0) (k : Costs G Y.read V.read 0) :
    Costs G (join X Y).read (join U V).read 0 := by
  rintro ⟨x,y⟩ ε he
  obtain ⟨s,hs⟩ := h x (ε/2) (half_pos he)
  obtain ⟨t,ht⟩ := k y (ε/2) (half_pos he)
  refine ⟨s ×ˢ t, ?_⟩
  filter_upwards [hs,ht] with u ⟨a,ha,la⟩ ⟨b,hb,lb⟩
  exact ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,by dsimp [join]; linarith⟩

instance : Add (Panel G) := ⟨Quotient.map₂ join (by
  intro x u hx y v hy
  exact ⟨join_le hx.1 hy.1,join_le hx.2 hy.2⟩)⟩

theorem add_rows :
    showRows G A + showRows G B =
    showRows G (fun a : α × β => fun u => A a.1 u + B a.2 u) := rfl

theorem eq_reindex (e : α ≃ β) (h : ∀ a, ∀ᶠ u in G, A a u = B (e a) u) :
    showRows G A = showRows G B := by
  apply le_antisymm
  · refine Costs.of_le (fun a => ⟨e a, ?_⟩)
    filter_upwards [h a] with u hu
    simp [hu]
  refine Costs.of_le (fun b => ⟨e.symm b, ?_⟩)
  filter_upwards [h (e.symm b)] with u hu
  simp [hu]

instance : Zero (Panel G) := ⟨value G 0⟩

instance : AddCommMonoid (Panel G) where
  add_comm := by
    refine ind ?_
    intro α A
    refine ind ?_
    intro β B
    rw [add_rows,add_rows]
    exact eq_reindex (Equiv.prodComm ..) fun a => Eventually.of_forall (fun _ => add_comm ..)
  add_assoc := by
    refine ind ?_
    intro α A
    refine ind ?_
    intro β B
    refine ind ?_
    intro γ C
    simp only [add_rows]
    exact eq_reindex (Equiv.prodAssoc ..) fun a => Eventually.of_forall (fun _ => add_assoc ..)
  zero_add := by
    refine ind ?_
    intro α A
    change value G 0 + _ = _
    rw [value,add_rows]
    exact eq_reindex (Equiv.punitProd α) fun a => Eventually.of_forall (fun _ => zero_add _)
  add_zero := by
    refine ind ?_
    intro α A
    change _ + value G 0 = _
    rw [value,add_rows]
    exact eq_reindex (Equiv.prodPUnit α) fun a => Eventually.of_forall (fun _ => add_zero _)
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Panel G) where
  add_le_add_left := by
    refine ind ?_
    intro α A
    refine ind ?_
    intro β B h
    refine ind ?_
    intro γ C
    rw [add_comm _ (showRows G C),add_comm _ (showRows G C)]
    exact join_le (X:=⟨γ,C⟩) (Y:=⟨α,A⟩) (U:=⟨γ,C⟩) (V:=⟨β,B⟩) (Costs.refl G C) h

@[simp] theorem value_zero : value G 0 = 0 := rfl

theorem value_add (G : Filter Ω) (a b : ℝ) :
    value G (a+b) = value G a + value G b := by
  unfold value
  rw [add_rows]
  exact eq_reindex (Equiv.prodPUnit Unit).symm (fun _ => Eventually.of_forall fun _ => rfl)

theorem nsmul_value (G : Filter Ω) (a : ℝ) (n : ℕ) :
    n • value G a = value G (↑n * a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,ih,Nat.cast_succ,add_mul,one_mul,value_add]

theorem value_le (h : c ≤ d) : value G c ≤ value G d :=
  Costs.of_le fun _ => ⟨(),Eventually.of_forall fun _ => by simpa using h⟩

theorem add_value (A : α → Ω → ℝ) (c : ℝ) :
    showRows G A + value G c = showRows G (fun i u => A i u + c) := by
  rw [value,add_rows]
  exact eq_reindex (Equiv.prodPUnit α) fun _ => Eventually.of_forall fun _ => rfl

theorem toCosts : showRows G A ≤ showRows G B + value G c ↔ Costs G A B c := by
  rw [add_value,le_rows]
  simp only [Costs,add_zero]

theorem matchRows :
    showRows G A = showRows G B ↔ Costs G A B 0 ∧ Costs G B A 0 := by
  rw [← le_rows,← le_rows,le_antisymm_iff]

theorem nsmul_rows (A : α → Ω → ℝ) {n : ℕ} (hn : 0 < n) :
    n • showRows G A = showRows G (fun a u => (n:ℝ)*A a u) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [succ_nsmul,ih,add_rows]
    refine matchRows.mpr ⟨?_,?_⟩
    · rintro ⟨a,b⟩ ε he
      refine ⟨{a,b},Eventually.of_forall fun u => ?_⟩
      rw [Nat.cast_succ]
      rcases le_total (A a u) (A b u) with h|h
      · exact ⟨b,by simp,by nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]⟩
      exact ⟨a,by simp,by linarith⟩
    refine Costs.of_le fun a => ⟨(a,a),Eventually.of_forall fun u => ?_⟩
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

theorem nsmul_le {n : ℕ} (hn : 0 < n) {X Y : Panel G} :
    n • X ≤ n • Y → X ≤ Y := by
  apply (show ∀ (X Y : Panel G), n • X ≤ n • Y → X ≤ Y from ?_) X Y
  refine ind ?_
  intro α A
  refine ind ?_
  intro β B
  rw [nsmul_rows _ hn,nsmul_rows _ hn,le_rows,le_rows]
  intro h a ε he
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨s,hs⟩ := h a (n*ε) (mul_pos hp he)
  refine ⟨s,?_⟩
  filter_upwards [hs] with u ⟨b,hb,le⟩
  refine ⟨b,hb,?_⟩
  rw [← mul_le_mul_iff_right₀ hp]
  simpa [mul_add] using le
end Panel
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
