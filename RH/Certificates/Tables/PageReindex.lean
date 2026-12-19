module
public import RH.Certificates.Tables.PageQuery

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead

variable {K : Subfield ℂ} {X Y : Type} {w : ℚ ≃+* K}
    {L : Layout Plane X} {M : Layout Plane Y} {T : X → K} {U : Y → K}

structure Copy (w : ℚ ≃+* K) (L : Layout Plane X) (T : X → K) where
  c : RawCode
  e : Fin c.n ≃ X
  lay : c.layout = (L.map index).comap e
  te : c.tensor w = T ∘ e

namespace Copy
lemma exists_rep (w : ℚ ≃+* K) [Finite X] (L : Layout Plane X) (T : X → K) :
    Nonempty (Copy w L T) := by
  obtain ⟨c,e,lay,te,_⟩ := RawCode.represents w (L.map index) T
  exact ⟨c,e,lay,te⟩

variable (a : Copy w L T)

lemma coord (i : Fin a.c.n) : w (a.c.coeff i) = T (a.e i) := congrFun a.te i

lemma page [Finite X] :
    Watch.place (a.c.obj w) = Obj.map snap (ticket L T) := by
  rw [named a.lay a.te, Watch.place,Obj.map_map]
  rfl

lemma next [Finite X] {z : Fin a.c.n → ℚ} {V : X → K} (h : ∀ i, w (z i) = V (a.e i)) :
    Watch.place ((write a.c z).obj w) = Obj.map snap (ticket L V) :=
  page (w:=w) (L:=L) (T:=V) ⟨write a.c z,a.e,a.lay,funext h⟩

lemma nz (nt : T ≠ 0) : live a.c.coeff = true := by
  rw [live_iff w]
  intro h
  apply nt
  funext i
  simpa only [Pi.zero_apply,Function.comp_apply,a.coord,Equiv.apply_symm_apply] using
    congrFun h (a.e.symm i)

variable [NumberField K]

lemma collate [Fintype X] (b : Copy w M U)
    (v : FinPlace K) (f : X × Y → K) (hf : (L.prod M).Pure f)
    (hi : ∀ i, v.reading (f i) ≤ 1) (eq : ∀ y, U y = ∑ x, T x * f (x,y)) :
    ∃ u : Kernel Grid (Fin a.c.n) (Fin b.c.n),
    u.test (rel a.c) (rel b.c) a.c.coeff b.c.coeff v.resPrime.val = true := by
  apply (at_kernel_iff w v a.c.layout b.c.layout a.c.coeff b.c.coeff
    (rel a.c) (rel b.c) (rel_iff a.c) (rel_iff b.c)).mp
  let g (i : Fin a.c.n × Fin b.c.n) := (a.e i.1,b.e i.2)
  refine ⟨f ∘ g,?_,fun i => hi _,?_⟩
  · have hp := hf.map index
    rw [Layout.map_prod] at hp
    have loc : (a.c.layout.prod b.c.layout).Local ((L.map index).prod (M.map index)) g := by
      rw [a.lay,b.lay]
      exact fun _ _ _ h => h
    exact hp.pull loc
  intro j
  simp only [a.coord,b.coord,eq,Function.comp_apply,g]
  exact (a.e.sum_comp (fun x => T x * f (x,b.e j))).symm

end Copy

end Certified.RationalRead
end
