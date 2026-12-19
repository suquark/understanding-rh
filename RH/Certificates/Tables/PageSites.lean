module
public import RH.Certificates.Commands.CodeCover
public import RH.Certificates.Tables.RatChecks
public import RH.Certificates.Unified.UnifiedRequests

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead

def rel (c : RawCode) (s : Grid) (x y : Fin c.n) := decide (c.sameAt s x y)

lemma rel_iff (c : RawCode) (s : Grid) (x y : Fin c.n) :
    rel c s x y = true ↔ c.layout.rel s x y := by
  rw [rel,decide_eq_true_eq,c.sameAt_iff]

/-- List only nonconstant coordinates. Coincident sites cause no difficulty. -/
def support (c : RawCode) : Finset Grid :=
  (Finset.univ.filter (fun i => ∃ x y, c.color i x ≠ c.color i y)).image c.site

lemma support_iff (c : RawCode) (s : Grid) : s ∈ support c ↔ s ∈ c.layout.supp := by
  rw [RawCode.layout,Layout.supp_map]
  simp only [support,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_image]
  rfl

noncomputable section
open scoped Classical

def sites (B : Finset Grid) : Finset Plane := B.image Survey.site
lemma sites_ok (B : Finset Grid) : RationalSites (sites B) := by
  apply rat_iff.mpr
  intro a ha
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp ha
  exact site_fixed g

lemma sites_exact {B : Finset Plane} (rat : RationalSites B) :
    sites (B.image index) = B := by
  rw [sites,Finset.image_image]
  exact Finset.image_congr (g:=id) (fun b hb => rat_iff.mp rat b hb) |>.trans (Finset.image_id ..)

lemma site_left (u : Grid) : index (Survey.site u) = u := by
  have h : Function.Injective Survey.site := by
    intro a b e
    funext i
    have eq : (a i : ℝ) = (b i : ℝ) := congrArg (fun t : Plane => t i) e
    exact_mod_cast eq
  exact h (site_fixed u)

lemma support_ok {c : RawCode} {B : Finset Grid} (sub : support c ⊆ B) :
    (c.layout.map Survey.site).supp ⊆ sites B := by
  rw [Layout.supp_map]
  rintro _ ⟨u,hu,rfl⟩
  exact Finset.mem_image_of_mem _ (sub ((support_iff c u).mpr hu))

lemma support_cover {c : RawCode} {X : Type} {L : Layout Plane X} {B : Finset Plane}
    {e : Fin c.n ≃ X} (eq : c.layout = (L.map index).comap e)
    (sub : L.supp ⊆ B) : support c ⊆ B.image index := by
  intro u hu
  rw [support_iff,eq,Layout.supp_comap,Layout.supp_map] at hu
  obtain ⟨a,h,rfl⟩ := hu
  exact Finset.mem_image_of_mem _ (sub h)

variable {K : Subfield ℂ}

lemma as_named (x : GridObj K) : Obj.map index (Watch.place x) = x := by
  rw [Watch.place,Obj.map_map,show index ∘ Survey.site = id from funext site_left,Obj.map_id]

lemma print_eq (c : RawCode) (w : ℚ ≃+* K) :
    Watch.place (c.obj w) = ticket (c.layout.map Survey.site) (c.tensor w) := rfl

lemma renamed {X Y : Type} [Finite X] [Finite Y] {L : Layout Grid X} {M : Layout Grid Y}
    {z : X → K} {y : Y → K} (e : Y ≃ X) (eq : M = L.comap e) (hh : y = z ∘ e) :
    (Raw.of M y).obj = (Raw.of L z).obj := by
  rw [eq,hh]
  exact Raw.obj_eq.mpr (.inl ⟨e,fun _ _ _ h => h,fun _ => rfl⟩)

lemma named {X : Type} [Finite X] {c : RawCode} {L : Layout Plane X}
    {T : X → K} {w : ℚ ≃+* K} {e : Fin c.n ≃ X}
    (eq : c.layout = (L.map index).comap e) (val : c.tensor w = T ∘ e) :
    c.obj w = Obj.map index (ticket L T) :=
  renamed (L:=L.map index) (z:=T) e eq val

end
end Certified.RationalRead
end
