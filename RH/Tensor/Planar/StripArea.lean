module
public import RH.Tensor.Planar.DiskBasic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
A row of exposed terminals. Consecutive marked vertices are already
joined at ports 1 and 3. Neither end of the row has to be a stub.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
open Function
variable {V : Type} {G : Map V}

private theorem vertexShift (a b x y d e f : Plane) (hf : d + e + f + - b = 0) :
    area [a,b,x,y] = area [0,b+a,x,y] + wedge a b ∧
    area [d,e,f,-b] = area [d+a,e,f,-(b+a)] + (wedge a d - wedge a b) := by
  have h : f = b - (d+e) := by
    rw [add_neg_eq_zero] at hf
    exact eq_sub_of_add_eq' hf
  subst f
  simp [area_cons,wedge]
  constructor <;> ring

/-- Move the first boundary value through the path edge and add it to
the second value. The same wedge is removed from both area sums. -/
private theorem prepend {v w : V} [Fintype V] (h : v ≠ w)
    (stub : G.flip (v,0) = (v,0)) (edge : G.flip (v,1) = (w,3))
    (other : G.flip (w,0) = (w,0))
    {l : List (Dart V)} (hl : ∀ d ∈ l, d.2 = 0)
    (noV : (v,0) ∉ l) (noW : (w,0) ∉ l) (closed : G.Disk ((w,0)::l)) : G.Disk ((v,0)::(w,0)::l) := by
  classical
  intro u hu
  let a := u (v,0)
  let b := u (v,1)
  let d := u (w,0)
  let y (p : Dart V) : Plane :=
    if p = (v,0) then 0 else if p = (v,1) ∨ p = (w,0) then u p + a else
    if p = (w,3) then -(b+a) else u p
  have hw : u (w,3) = -b := by
    rw [← edge]
    exact hu.neg _ (by simpa using show (v,1) ∉ l from fun z => (by decide : (1 : Port) ≠ 0) (hl _ z))
  have back : G.flip (w,3) = (v,1) := by rw [← edge,G.flip_flip]
  have flow : G.Flow ((w,0)::l) y := by
    constructor
    · intro i
      have hs := hu.sum i
      rw [Fin.sum_univ_four] at hs ⊢
      by_cases iv : i = v
      · subst i
        simpa [y,a,b,h, add_assoc,add_comm,add_left_comm] using hs
      by_cases iw : i = w
      · subst i
        simpa [y,h.symm,hw,add_assoc,add_comm,add_left_comm] using hs
      simpa [y,iv,iw] using hs
    · intro i hi
      by_cases hv : i = (v,0)
      · simp [hv,y,stub]
      by_cases hv' : i = (v,1)
      · simp [hv',edge,y,b,h.symm]
      by_cases hw' : i = (w,3)
      · simp [hw',back,y,b,h]
      have hx : i ≠ (w,0) := fun e => hi (by simp [e])
      have hn : ∀ p, G.flip i = p ↔ i = G.flip p := fun p => G.involutive.eq_iff
      simp only [y,hn,stub,other,edge,back,hv,hv',hw',hx,or_self,ite_false]
      exact hu.neg _ (by simp [hv,hi])
  have localEq (i : V) :
      vertexArea u i = vertexArea y i +
      (if i = v then wedge a b else 0) +
      (if i = w then wedge a d - wedge a b else 0) := by
    have z := vertexShift a b (u (v,2)) (u (v,3)) d (u (w,1)) (u (w,2))
      (by simpa [Fin.sum_univ_four,hw,d] using hu.sum w)
    by_cases iv : i = v
    · subst i
      simpa [vertexArea,y,a,b,h] using z.1
    by_cases iw : i = w
    · subst i
      simpa [vertexArea,y,h.symm,hw,d] using z.2
    simp [vertexArea,y,iv,iw]
  have total : totalArea u = totalArea y + wedge a d := by
    rw [totalArea_eq,totalArea_eq]
    simp_rw [localEq]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp [add_assoc]
  have same : l.map y = l.map u := by
    refine List.map_congr_left ?_
    intro i hi
    have hi0 := hl i hi
    have fv : i ≠ (v,0) := fun eq => noV (eq ▸ hi)
    have fw : i ≠ (w,0) := fun eq => noW (eq ▸ hi)
    have n1 : i ≠ (v,1) := fun eq => (by decide : (1:Port) ≠ 0) ((congrArg Prod.snd eq).symm.trans hi0)
    have n3 : i ≠ (w,3) := fun eq => (by decide : (3:Port) ≠ 0) ((congrArg Prod.snd eq).symm.trans hi0)
    simp [y,fv,fw,n1,n3]
  rw [total, closed y flow, List.map_cons, same]
  simp [y,h.symm,area_cons,wedge,d,a]
  ring

theorem Disk.fromPath [Finite V] (closed : G.Disk []) {n : ℕ}
    (r : Fin (n+1) → V) (inj : Injective r)
    (st : ∀ i, G.flip (r i,0) = (r i,0))
    (path : ∀ i : Fin n, G.flip (r i.castSucc,1) = (r i.succ,3)) :
    G.Disk (List.ofFn fun i => (r i,0)) := by
  let := Fintype.ofFinite V
  induction n with
  | zero =>
    rw [show (List.ofFn fun i => (r i,(0 : Port))) = [(r 0,0)] by simp]
    intro u hu
    have zero : u (r 0,0) = 0 := by
      simpa using hu.boundary_sum (by simp) (by simp [st])
    refine (closed _ ⟨hu.sum,fun d _ => ?_⟩).trans (by simp)
    by_cases hd : d = (r 0,0)
    · simp [hd,st,zero]
    exact hu.neg _ (by simp [hd])
  | succ n ih =>
    have ne : r 0 ≠ r (Fin.succ 0) := inj.ne (Ne.symm (Fin.succ_ne_zero _))
    have rest := ih (r ∘ Fin.succ) (inj.comp (Fin.succ_injective _))
      (fun i => st i.succ) (fun i => path i.succ)
    rw [List.ofFn_succ,List.ofFn_succ]
    rw [List.ofFn_succ] at rest
    refine prepend ne (st _) (path 0) (st _) ?_ ?_ ?_ rest
    · simp
    · simp [inj.eq_iff]
    · simp [inj.eq_iff]
      intro i hi
      exact Fin.succ_ne_zero _ (Fin.succ_injective _ hi)

theorem Panel.disk [Finite V] {b : ℕ} {terminal : V → Option (Fin b)}
    (h : G.Panel terminal) : G.Disk (List.ofFn fun i => (h.root i,0)) := by
  obtain _|n := b
  · simpa using h.closed
  apply h.closed.fromPath h.root h.root_injective h.flip_root
  intro i
  have e := (h.path _ _ (h.terminal_root i.castSucc)).2.1 i.succ rfl
  exact Prod.ext (h.eq_root (congrArg Prod.fst e)) (by have := congrArg Prod.snd e; exact this)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
