module
public import RH.Prices.Fractions.ScaleBounds
public import RH.Prices.Joint.Bridge
public import RH.Prices.Joint.Upper

/-! Only the finitely many positions at the two ends of the motion and
at its prescribed fraction enter the comparison. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open CatLocal.Approx
open scoped Classical
namespace InsertRows
variable {K I : Type} [Field K] {A : Rows K I} {o x z p q : I}

namespace Uniform.Regular
open Certified.Kit.LocalSheet.Dynamic
variable {G : Filter (Row K)} [G.NeBot] (h : Regular G)
include h

omit [G.NeBot] in
theorem between (a b : Plane) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ w in G, Between (distTable w) a b ((1-t) • a+t • b) t := by
  have u : 1-t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact (h.parallel a _ a b t ht (by module)).and
    (h.parallel _ b a b (1-t) u (by module))

theorem convexWithin {J Y : Type} [Finite Y] (L : Layout J Y) (T : Y → K)
    (ne : T ≠ 0) (p q : J → Plane) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, w (Raw.of (L.map ((1-t) • p+t • q)) T).obj ≤
      (1-t)*w (Raw.of (L.map p) T).obj + t*w (Raw.of (L.map q) T).obj + δ := by
  let z := (1-t) • p + t • q
  let s := L.finite_supp.toFinset
  let E := insert 0 (s.image p ∪ s.image q ∪ s.image z)
  let base : E := ⟨0,Finset.mem_insert_self ..⟩
  let ι : E → Plane := Subtype.val
  let cut (f : J → Plane) (i : J) :=
    if h : i ∈ s ∧ f i ∈ E then (⟨f i,h.2⟩ : E) else base
  have ok (i : J) (hi : i ∈ s) :
      ι (cut p i) = p i ∧ ι (cut q i) = q i ∧ ι (cut z i) = z i := by
    have a : p i ∈ E := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem p hi)))
    have b : q i ∈ E := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem q hi)))
    have c : z i ∈ E := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem z hi))
    simp [ι,cut,hi,a,b,c]
  let A : Rows K Plane := ⟨G,inferInstance,h.laws,h.bounded⟩
  let B := A.read ι 1 zero_le_one
  have mid (i : J) : B.sees (fun D => Between D (cut p i) (cut q i) (cut z i) t) := by
    apply Rows.read_iff.mpr
    by_cases hi : i ∈ s
    · obtain ⟨a,b,c⟩ := ok i hi
      simp only [Between,one_mul,a,b,c]
      exact h.between (p i) (q i) ht
    filter_upwards [h.pseudo] with w d
    simp [Between,cut,hi,d.self]
  have stat (i : J) (hi : i ∉ s) : cut p i = cut z i ∧ cut q i = cut z i := by simp [cut,hi]
  have render (f : J → Plane) (e : ∀ i ∈ s, ι (cut f i) = f i) :
      Obj.map ι (Raw.of (L.map (cut f)) T).obj = (Raw.of (L.map f) T).obj := by
    rw [←Raw.map_obj]
    change (Raw.of ((L.map (cut f)).map ι) T).obj = _
    rw [← Layout.map_comp,L.map_congr (f:=ι ∘ cut f) (g:=f)
      (fun i hi => e i (L.finite_supp.mem_toFinset.mpr hi))]
  have test := (ofSheet B.laws B.cap).upper ht (cut p) (cut q) (cut z)
    (fun i => (mid i).mono fun _ e => fee_between e) s stat L T ne hd
  have f := eventually_map.mp test
  change ∀ᶠ w in G, 1*w (Obj.map ι (Raw.of (L.map (cut z)) T).obj) ≤
    (1-t)*(1*w (Obj.map ι (Raw.of (L.map (cut p)) T).obj)) +
    t*(1*w (Obj.map ι (Raw.of (L.map (cut q)) T).obj)) + δ at f
  simpa only [one_mul,render p (fun i hi => (ok i hi).1),
    render q (fun i hi => (ok i hi).2.1),render z (fun i hi => (ok i hi).2.2)] using f

end Uniform.Regular
end InsertRows
end
