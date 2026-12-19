module
public import RH.Prices.Interpolate.Gap
public import RH.Prices.Sampling.FitPull

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

structure Rows (K I : Type) [Field K] where
  rows : Filter (Obj K I → ℝ)
  live : rows.NeBot
  laws : Sheet rows id
  cap : Bounded rows
attribute [instance] Rows.live

def flat (d : Distance I) (a : I × I) := d a.1 a.2

def LinearTest (a : Distance I → ℝ) := ∃ f : Line (I × I), ∀ d, f.val (flat d) = a d

namespace LinearTest
variable {a b : Distance I → ℝ}
theorem edge (x y : I) : LinearTest (fun d => d x y) :=
  ⟨.var (x,y),fun _ => rfl⟩
theorem const (r : ℝ) : LinearTest (fun _ : Distance I => r) :=
  ⟨.fixed r,fun _ => rfl⟩
theorem sub (ha : LinearTest a) (hb : LinearTest b) :
    LinearTest (fun d => a d - b d) := by
  obtain ⟨g,h⟩ := ha
  obtain ⟨u,v⟩ := hb
  exact ⟨.sub g u,fun d => by rw [Line.val,h,v]⟩
theorem add (ha : LinearTest a) (hb : LinearTest b) :
    LinearTest (fun d => a d + b d) := by
  obtain ⟨g,h⟩ := ha
  obtain ⟨u,v⟩ := hb
  exact ⟨plus g u,fun d => by simp [plus,h,v]⟩
theorem mul (r : ℝ) (ha : LinearTest a) : LinearTest (fun d => r*a d) := by
  obtain ⟨g,h⟩ := ha
  exact ⟨.mul r g,fun d => by rw [Line.val,h]⟩
theorem right (r : ℝ) (ha : LinearTest a) : LinearTest (fun d => a d*r) :=
  by simpa only [mul_comm r] using ha.mul r
theorem div (r : ℝ) (ha : LinearTest a) : LinearTest (fun d => a d/r) :=
  by simpa only [div_eq_mul_inv] using ha.right r⁻¹
theorem pull (f : I → J) (ha : LinearTest a) :
    LinearTest (fun d : Distance J => a (d.pull f)) := by
  obtain ⟨g,h⟩ := ha
  refine ⟨g.subst (fun k => .var (f k.1,f k.2)),fun d => ?_⟩
  rw [Line.val_subst]
  exact h (d.pull f)
end LinearTest

macro "wire_linear" : tactic =>
  `(tactic| repeat' first | assumption | apply LinearTest.edge | apply LinearTest.const | apply LinearTest.add | apply LinearTest.sub | apply LinearTest.mul | apply LinearTest.right | apply LinearTest.div)

variable {L : Type} {A : Rows K I} {B : Rows K J}
abbrev Rows.sees (A : Rows K I) (P : Distance I → Prop) :=
  ∀ᶠ p in A.rows, P (distTable p)

def Keeps (A : Rows K I) (i : I → J) (B : Rows K J) : Prop :=
  ∀ a b : Distance I → ℝ, LinearTest a → LinearTest b →
    A.sees (fun d => a d ≤ b d) → B.sees (fun d => a (d.pull i) ≤ b (d.pull i))

def Sharp (A : Rows K I) :=
  ∀ a b : Distance I → ℝ, LinearTest a → LinearTest b →
    (∀ ε : ℝ, 0 < ε → A.sees (fun d => a d ≤ b d + ε)) →
      A.sees (fun d => a d ≤ b d)

lemma sharp_of_settled (cl : Settled A.rows id) : Sharp A := by
  have st : Settled A.rows (fun p => flat (distTable p)) :=
    cl.linear (fun k : I × I => .var (Raw.edge K k.1 k.2 (Fin 2)).obj)
  rintro a b ⟨f,h⟩ ⟨g,k⟩ ok
  have close : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in A.rows,
      f.val (flat (distTable p)) ≤ g.val (flat (distTable p)) + ε := by
    intro ε he
    simpa only [h,k] using (show ∀ᶠ p in A.rows, a (distTable p) ≤ b (distTable p) + ε from ok ε he)
  simpa only [Rows.sees,h,k] using st.le (f:=f) (g:=g) close

lemma preserves_dist {i : I → J} (h : Preserves A.rows i B.rows) : Keeps A i B := by
  rintro a b ⟨f,u⟩ ⟨g,v⟩ ok
  let j (k : I × I) : Line (Obj K I) := .var (Raw.edge K k.1 k.2 (Fin 2)).obj
  have held : ∀ᶠ p in A.rows, (f.subst j).val p ≤ (g.subst j).val p := by
    filter_upwards [ok] with p r
    rw [Line.val_subst,Line.val_subst]
    change f.val (flat (distTable p)) ≤ g.val (flat (distTable p))
    rwa [u,v]
  filter_upwards [h.le _ _ held] with q r
  have eq : (fun k => (j k).val (q ∘ Obj.map i)) = flat (Distance.pull (distTable q) i) :=
    funext fun k => mapped q k.1 k.2
  rw [Line.val_subst,Line.val_subst,eq,u,v] at r
  exact r

namespace Keeps
variable {i : I → J} (h : Keeps A i B)
include h

theorem le (a b : Distance I → ℝ) (ok : A.sees (fun d => a d ≤ b d))
    (ha : LinearTest a := by wire_linear) (hb : LinearTest b := by wire_linear) :
    B.sees (fun d => a (d.pull i) ≤ b (d.pull i)) := h a b ha hb ok

theorem eq (a b : Distance I → ℝ) (ok : A.sees (fun d => a d = b d))
    (ha : LinearTest a := by wire_linear) (hb : LinearTest b := by wire_linear) :
    B.sees (fun d => a (d.pull i) = b (d.pull i)) := by
  filter_upwards [h a b ha hb (ok.mono fun _ u => u.le),
    h b a hb ha (ok.mono fun _ u => u.ge)] with q u v
  exact le_antisymm u v

theorem between {a b c : I} {t : ℝ} (ok : A.sees (fun d => Between d a b c t)) :
    B.sees (fun d => Between d (i a) (i b) (i c) t) := by
  exact (h.eq (fun d => d a c) (fun d => t*d a b) (ok.mono fun _ u => u.1)).and
    (h.eq (fun d => d c b) (fun d => (1-t)*d a b) (ok.mono fun _ u => u.2))

theorem trans {C : Rows K L} {j : J → L} (k : Keeps B j C) : Keeps A (j ∘ i) C :=
  fun _ _ ha hb ok => k _ _ (ha.pull i) (hb.pull i) (h _ _ ha hb ok)
end Keeps

end InsertRows
