module
public import RH.Prices.Sampling.FitLocal
public import RH.Tensor.Edges.Defs
import all RH.Tensor.Edges.Crossing
import RH.Tensor.Crossing.Growth
public import RH.Tensor.Crossing.Integral
import RH.Prices.Supply.Stable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Following the factorizations in EdgeCharge and EdgeCross, charge
each transmitted index at its actual price on the same row. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter ShortFit
open scoped Classical
noncomputable section
namespace FiniteRoutes

public abbrev Row (K S : Type) [Field K] := Obj K S → ℝ

variable {K S X Y : Type} [Field K] {F : Filter (Row K S)}

@[expose] public def edge (i j : S) (U : Type) [Finite U] (p : Row K S) := p (Raw.edge K i j U).obj

def Charge (F : Filter (Row K S)) [Finite X] (L : Layout S X) (T : X → K)
    (a : Row K S → ℝ) : Prop :=
  ∀ᶠ p in F, p (Raw.of L T).obj ≤ a p

variable (law : Sheet F id)

section
variable [Finite X] {L : Layout S X} {T : X → K} {M : Layout S Y} {U : Y → K}
  {a b : Row K S → ℝ}

include law

lemma mul_le (x y : Obj K S) :
    ∀ᶠ p in F, p (x*y) ≤ p x + p y := by
  by_cases hx : x = 0
  · subst x
    filter_upwards [law.nonneg y] with p h
    simpa using h
  by_cases hy : y = 0
  · subst y
    filter_upwards [law.nonneg x] with p h
    simpa using h
  exact (law.mul hx hy).mono fun _ e => e.le

lemma Charge.res [Finite Y] (h : Charge F L T a) (hr : L.Res T M U) :
    Charge F M U a := by
  have hz : (Raw.of L T).obj.Res (Raw.of M U).obj := Obj.res_obj.mpr hr
  exact ((law.res hz).and h).mono fun _ z => z.1.trans z.2

lemma Charge.pull [Finite Y] (h : Charge F L T a) {f : Y → X} (hf : M.Local L f) :
    Charge F M (fun y => T (f y)) a :=
  h.res law (Layout.res_pull _ hf)

lemma Charge.contract [Fintype Y] {V : X × Y → K} (h : Charge F (L.prod M) V a) :
    Charge F L (fun x => ∑ y, V (x,y)) a :=
  h.res law (Layout.res_contract ..)

lemma Charge.mul {T' : X → K} (h : Charge F L T a) (k : Charge F L T' b) :
    Charge F L (fun x => T x * T' x) (fun p => a p + b p) := by
  apply Charge.pull (T := tmul T T') law _ (L.local_id.prod L.local_id)
  filter_upwards [mul_le law (Raw.of L T).obj (Raw.of L T').obj,h,k] with p m e f
  exact m.trans (add_le_add e f)

lemma local_charge {i : S} (h : L.At i T) : Charge F L T (fun _ => 0) := by
  filter_upwards [law.res (Obj.Res.pure (r:=Raw.of L T) one_ne_zero h.pure), law.one] with p a b
  exact a.trans_eq b

lemma Charge.send [Fintype Y] [Nonempty Y] {i j : S} {V : X × Y → K}
    (h : Charge F (L.prod (.atom j Y)) V a) {f : X → Y} (hf : L.At i f) :
    Charge F L (fun x => V (x,f x)) (fun p => a p + edge i j Y p) := by
  have hk : (L.prod (.atom j Y)).Local (Layout.wire i j Y) (fun x => (f x.1, x.2)) :=
    (hf.local_atom.comp (Layout.local_fst _ _)).prod (Layout.local_snd _ _)
  have wire : Charge F (Layout.wire i j Y) (Tensor.wire Y K) (edge i j Y) :=
    Eventually.of_forall fun _ => le_rfl
  simpa [Tensor.wire] using (h.mul law (wire.pull law hk)).contract law

/-- The only collective label required for adding the two factorizations. -/
lemma Charge.add [Finite S] {T' : X → K} (h : Charge F L T a) (k : Charge F L T' b)
    (ne : T+T' ≠ 0) :
    Charge F L (T+T') (fun p => max (a p) (b p) + p (Raw.label K (id : S → S) Bool).obj) := by
  let t := fun i : Bool => cond i T T'
  have eq : ∑ i, t i = T+T' := by simp [t]
  have nz : (Raw.of L (∑ j, t j)).obj ≠ 0 := Raw.obj_ne.mpr (by rwa [eq])
  let V := Certified.summands L t id nz
  let z := (Raw.label K (id : S → S) Bool).obj
  have cert := Cert.plus L t id (by simp) V nz (fun _ => Set.mem_range_self _)
  rw [← eq]
  filter_upwards [law.tx nz cert,h,k,mul_le law (Raw.of L T).obj z,
    mul_le law (Raw.of L T').obj z] with p hit ha hb u v
  obtain ⟨y,hy,hpy⟩ := hit
  obtain ⟨j,rfl⟩ := (show ∃ j, (Raw.of L (t j)).obj * z = y from hy)
  cases j
  · exact hpy.trans (v.trans (add_le_add_left (hb.trans (le_max_right ..)) _))
  · exact hpy.trans (u.trans (add_le_add_left (ha.trans (le_max_left ..)) _))

end


section Cut
variable {R : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
include law

theorem centered {I : Type} [Finite I] {L : Layout S I} (f : X → Y → R → K)
    {i : I → X} {j : I → Y} {r : I → R} {x y p : S}
    (hi : L.At x i) (hj : L.At y j) (hr : L.At p r) :
    Charge F L (fun a => f (i a) (j a) (r a))
      (fun s => edge x p X s + edge y p Y s) := by
  have h : ((L.prod (.atom p Y)).prod (.atom p X)).At p
      (fun a => f a.2 a.1.2 (r a.1.1)) :=
    fun _ _ he => by dsimp only; rw [he.2 rfl, he.1.2 rfl, hr _ _ he.1.1]
  simpa only [zero_add] using
    ((local_charge law h).send law (hi.pull (L.local_fst _))).send law hj

theorem cut [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p q : S) :
    Charge F ((wl x y X).prod (wl z w Y)) f.eval
      (fun s => edge x p X s + edge z p Y s +
        (edge y q X s + edge w q Y s + edge p q R s)) := by
  let L := ((wl x y X).prod (wl z w Y)).prod (.atom p R)
  have hr : L.At p Prod.snd := fun _ _ h => h.2 rfl
  have hl := centered law f.left (i := fun a : Quad X Y × R => a.1.1.1)
    (j := fun a => a.1.2.1) (x := x) (y := z) (L := L)
    (fun _ _ h => h.1.1.1 rfl) (fun _ _ h => h.1.2.1 rfl) hr
  have hh := centered law f.right (L := L.prod (.atom q R))
    (i := fun a => a.1.1.1.2) (j := fun a => a.1.1.2.2) (r := Prod.snd)
    (x := y) (y := w) (p := q)
    (fun _ _ h => h.1.1.1.2 rfl) (fun _ _ h => h.1.1.2.2 rfl) (fun _ _ h => h.2 rfl)
  exact (hl.mul law (hh.send law hr)).contract law

theorem cut_rev [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p q : S) :
    Charge F ((wl x y X).prod (wl z w Y)) (f.eval ∘ rev)
      (fun s => edge x p X s + edge w p Y s +
        (edge y q X s + edge z q Y s + edge p q R s)) :=
  (cut law f x y w z _ _).pull law (f := rev) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩)
end Cut

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions

@[expose] public def sumCost (K S : Type) [Field K] [Finite S] (s : Row K S) :=
  s (Raw.label K (id : S → S) Bool).obj

include law

/-- At fixed dimensions, one row prices all wires in both layouts.
The only extra charge is the one-bit choice of summand. -/
public theorem shifted_bound [Fintype S] (x y z w p q m n : S) (H E T U : ℕ)
    (sz : T+U=2*(H+E)) :
    let X := ↥(states H)
    let Y := ↥(states E)
    ∀ᶠ s in F, edge x y X s + edge z w Y s ≤
      max (edge x p X s + edge z p Y s +
              (edge y q X s + edge w q Y s + edge p q (Crossing.Channel T) s))
          (edge x m X s + edge w m Y s +
              (edge y n X s + edge z n Y s + edge m n (Crossing.Channel U) s)) +
      sumCost K S s := by
  obtain ⟨f,g,hw⟩ := shifted (K:=K) H E T U sz
  have state (B : ℕ) : Nonempty ↥(states B) := ⟨⟨0,by simp⟩⟩
  have := state H
  have := state E
  have := state T
  have := state U
  have ne := WireGeometry.tmul_ne.mpr ⟨w_ne (K:=K) ↥(states H),w_ne ↥(states E)⟩
  have hq := (cut law f x y z w p q).add law (cut_rev law g x y z w m n)
    (by rwa [← hw])
  rw [← hw] at hq
  filter_upwards [hq,law.mul (Raw.edge_ne K x y ↥(states H)) (Raw.edge_ne K z w ↥(states E))]
    with s h eq
  exact eq.symm.trans_le h

end FiniteRoutes
end
