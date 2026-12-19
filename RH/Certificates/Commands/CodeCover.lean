module
public import RH.Certificates.Commands.CodeEqual

/-! Coverage is a mathematical statement about arbitrary finite types.
The decision procedures never enumerate such types. They run on Fin n. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace Certified
open Watch

namespace RawCode
variable {K : Type} [Field K]

theorem colors {n : ℕ} {S : Type} (L : Layout S (Fin n)) :
    ∃ a : S → Fin n → ℕ, (∀ s x, a s x < n) ∧
      ∀ s x y, a s x = a s y ↔ L.rel s x y := by
  refine ⟨fun s x => (L.coord s x).out.val,fun _ _ => Fin.isLt _,?_⟩
  intro s x y
  rw [← L.coord_eq_iff]
  constructor
  · intro h
    have e := congrArg (L.coord s) (Fin.ext h : (L.coord s x).out = (L.coord s y).out)
    rwa [L.coord_out,L.coord_out] at e
  · exact fun e => congrArg (fun i : L.Leg s => i.out.val) e

theorem colors_on {m n : ℕ} (L : Layout (Fin m) (Fin n)) :
    ∃ a : Fin m → Fin n → ℕ, ColorLaw a ∧ (∀ i x, a i x < n) ∧
      ∀ i x y, a i x = a i y ↔ L.rel i x y := by
  obtain ⟨a,cap,h⟩ := colors L
  refine ⟨a,⟨?_,?_⟩,cap,h⟩
  · exact fun _ _ good => L.separate fun i => (h i _ _).mp (good i)
  · intro x f
    obtain ⟨y,hg⟩ := L.glue x f
    exact ⟨y,fun i => (h i _ _).mpr (hg i)⟩

theorem onFin (w : ℚ ≃+* K) {n : ℕ} (L : Layout Grid (Fin n)) (T : Fin n → K) :
    ∃ (c : RawCode) (e : Fin c.n ≃ Fin n),
      c.layout = L.comap e ∧ c.tensor w = T ∘ e ∧ ∀ i x, c.color i x < c.n := by
  classical
  let _ := L.finite_supp.fintype
  let m := Fintype.card L.supp
  let g : Fin m ≃ L.supp := (Fintype.equivFin _).symm
  let s (i : Fin m) := (g i).val
  obtain ⟨a,cap,h⟩ := colors L
  have ok : ColorLaw (a ∘ s) := by
    constructor
    · intro x y same
      apply L.separate
      intro u
      by_cases p : u ∈ L.supp
      · have r := (h (s (g.symm ⟨u,p⟩)) x y).mp (same _)
        simpa only [s,Equiv.apply_symm_apply] using r
      · exact L.rel_of_notMem p x y
    · intro x f
      let t (u : Grid) := if m' : u ∈ L.supp then f (g.symm ⟨u,m'⟩) else x
      obtain ⟨y,hg⟩ := L.glue x t
      refine ⟨y,fun i => (h (s i) _ _).mpr ?_⟩
      have eq : t (s i) = f i := by simp [t,s,(g i).property]
      exact eq ▸ hg (s i)
  let c : RawCode := ⟨n,m,s,a ∘ s,w.symm ∘ T,ok⟩
  refine ⟨c,Equiv.refl _,?_,?_,fun i x => cap (s i) x⟩
  · apply Layout.ext
    intro u x y
    change (∀ i, s i = u → a (s i) x = a (s i) y) ↔ L.rel u x y
    constructor
    · intro all
      by_cases p : u ∈ L.supp
      · let i := g.symm ⟨u,p⟩
        have e : s i = u := by simp [s,i]
        exact (h u x y).mp (by simpa only [e] using all i e)
      · exact L.rel_of_notMem p x y
    · intro hu i hsu
      exact (h _ _ _).mpr (hsu.symm ▸ hu)
  · funext x
    exact w.apply_symm_apply (T x)

theorem represents (w : ℚ ≃+* K) {X : Type} [Finite X] (L : Layout Grid X) (T : X → K) :
    ∃ (c : RawCode) (e : Fin c.n ≃ X),
      c.layout = L.comap e ∧ c.tensor w = T ∘ e ∧ ∀ i x, c.color i x < c.n := by
  let e := (Finite.equivFin X).symm
  obtain ⟨c,u,r,l,cap⟩ := onFin w (L.comap e) (T ∘ e)
  exact ⟨c,u.trans e,r,l,cap⟩

theorem covers (w : ℚ ≃+* K) (x : GridObj K) : ∃ c : RawCode, c.obj w = x := by
  obtain ⟨r,rfl⟩ := Quotient.exists_rep x
  obtain ⟨c,e,h,t,_⟩ := represents w r.lay r.val
  exact ⟨c,Raw.obj_eq.mpr (.inl ⟨e,by
    change c.layout.Local r.lay e
    rw [h]
    exact r.lay.local_comap e,fun i => congrFun t i⟩)⟩

end RawCode
end Certified
