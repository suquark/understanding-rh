module
public import RH.Bounds.Cold.PairedHolds
import Mathlib.Tactic.Linarith

/-! Sending a letter costs one wire. The sender checks equality with its end of the wire. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Real
open scoped Classical RealInnerProductSpace
namespace UniformDigits.Line

open Schanuel TensorPrice Certified.Watch Direct
variable {k E F G : Type} [Field k] [Finite E] [Nonempty E]
  {V : View Plane E} {ν : Filter (Obj k Plane → ℝ)}

abbrev edge (a b : Plane) (G : Type) := View.copies {a,b} (id : G → G)

lemma separated (a b : Plane) (G : Type) : (edge a b G).Separates :=
  fun _ _ h => h a (Finset.mem_insert_self ..)

lemma wire (R : Width.Reading ν) (a b : Plane) (G : Type) [Finite G] [Nonempty G]
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in ν, |seat p (edge a b G) - dist a b * log (Nat.card G)| ≤ δ := by
  let g : Bool → Plane := fun i => if i then b else a
  let f : ↥({a,b} : Finset Plane) → Plane := Subtype.val
  have h : Set.range g = Set.range f := by
    ext t
    simp [f,g,eq_comm]
  have w := R.wire a b G hd
  simp only [Raw.edge_label] at w
  filter_upwards [R.res (Raw.label_drop (X:=G) k h.le),
    R.res (Raw.label_drop (X:=G) k h.ge),w] with p l r m
  unfold seat edge
  rw [seen_copies k (Finset.insert_nonempty ..)]
  exact (show |p (Raw.label k f G).obj * log 2 - _| ≤ δ from (le_antisymm l r) ▸ m)

omit [Nonempty E] in
lemma transmit {a : Plane} (b : Plane) {x : E → G} [Finite G] (h : V.Has a x) :
    (V.prod (edge a b G)).IRes (⊤ : Subring k) 1 (V ⊔ View.copy b x) 1 := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite G
  let A := V.prod (edge a b G)
  let L := Layout.atom b G
  let t (e : E) := (e, x e)
  let P (w : (E × G) × G) : (⊤ : Subring k) := if w.1.2 = x w.1.1 then 1 else 0
  let Q (w : (E × G) × G) : (⊤ : Subring k) := if w.1.2 = w.2 then 1 else 0
  have p : (A.prod L.view).Has a P := by
    intro i j h'
    have e : i.1.2 = j.1.2 := h'.1.2 (Finset.mem_insert_self ..)
    simp only [P,e,h h'.1.1]
  have q : (A.prod L.view).Has b Q := by
    intro i j h'
    have e : i.1.2 = j.1.2 := h'.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..))
    have d : i.2 = j.2 := h'.2 rfl
    simp only [Q,e,d]
  have hpush : A.IRes (⊤ : Subring k) 1 (V.prod L.view) (View.push t (1:E → k)) := by
    apply View.ires_kernel_image (f:=Prod.fst) (show V.comap Prod.fst ≤ A from le_sup_left)
      (p.pure.mul q.pure)
    intro i j
    rw [View.push_apply, Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_eq_single j]
    · by_cases he : e = i
      · subst e
        by_cases hj : j = x i
        · subst j
          simp [P,Q,t]
        · simp [P,Q,t,hj,Ne.symm hj]
      · simp [t,he]
    · intro z _ hne
      simp [Q,hne]
    · simp
  apply hpush.trans
  exact View.ires_of_push _ _ t fun _ _ _ h' => ⟨h'.1, fun e => h'.2 e⟩

end UniformDigits.Line
end
