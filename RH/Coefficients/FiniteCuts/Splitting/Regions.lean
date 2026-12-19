module
public import RH.Coefficients.FiniteCuts.Splitting.Calculus

/-! Sets used in the geometric argument need not themselves be
polyhedral. Each containment is certified by a finite union of systems
*inside* that set. Coordinates are divided by the common scale. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
def firstCoord : Plane →ₗ[ℝ] ℝ := innerₗ Plane !₂[1,0]

namespace Tables
open MvPolynomial Scene

variable {R L X J : Type} [CommRing R] [Fintype L] [Encodable L] [Encodable J]
    {T : Catalogue R L X} {p m a b : ℕ} {S U : Scene T}
variable {x y : Form R L} {A B C D : LimitSet}

structure Run (R L X J : Type) [CommRing R] where
  T : Catalogue R L X
  p : ℕ
  m : ℕ
  lines : J → Line
  K : Set ℝ
  pos : ∀ t ∈ K, 0 < t

def inside (E : Run R L X J) (i : ℕ) (x : Form R L) (F : Set Plane) :=
  ∃ A, Proves E.T E.p E.m E.lines (min i E.m) x A ∧
    ∀ t ∈ E.K, ∀ z ∈ A t, t⁻¹ • z ∈ F

variable {E : Run R L X J} {F H U V W : Set Plane} {i j : ℕ}

namespace inside

theorem mono (h : inside E i x F) (sub : F ⊆ H) : inside E i x H := by
  obtain ⟨A,h,k⟩ := h
  exact ⟨A,h,fun t ht z hz => sub (k t ht z hz)⟩

theorem lower (h : inside E i x F) (hj : j ≤ i) : inside E j x F := by
  obtain ⟨A,h,k⟩ := h
  exact ⟨A,h.lower (min_le_min hj le_rfl),k⟩

theorem top (h : inside E E.m x F) (a : ℕ) : inside E a x F := by
  obtain ⟨A,h,k⟩ := h
  rw [min_self] at h
  exact ⟨A,h.lower (min_le_right _ _),k⟩

theorem add (h : inside E i x F) (k : inside E i y H) : inside E i (x+y) (F ∪ H) := by
  obtain ⟨A,h,h'⟩ := h
  obtain ⟨B,k,k'⟩ := k
  exact ⟨_,h.add k,fun t ht z hz => hz.imp (h' t ht z) (k' t ht z)⟩

theorem meet (h : inside E i x F) (k : inside E i x H) : inside E i x (F ∩ H) := by
  obtain ⟨A,h,h'⟩ := h
  obtain ⟨B,k,k'⟩ := k
  exact ⟨_,h.meet k,fun t ht z hz => ⟨h' t ht _ hz.1,k' t ht _ hz.2⟩⟩

theorem smul (h : inside E i x F) (r : R) : inside E i (r • x) F := by
  obtain ⟨A,h,k⟩ := h
  exact ⟨A,h.smul r,k⟩

theorem bottom (E : Run R L X J) (x : Form R L) (F : Set Plane) : inside E 0 x F := by
  unfold inside
  rw [Nat.zero_min]
  exact ⟨_,Proves.bottom x,fun _ _ _ hz => False.elim hz⟩

theorem zero (E : Run R L X J) (i : ℕ) (F : Set Plane) : inside E i 0 F :=
  ⟨_,Proves.dvd (dvd_zero _),fun _ _ _ hz => False.elim hz⟩

theorem cut (h : inside E i x F) (c : J) :
    inside E i (takeLeft R L c x) (F ∩ (E.lines c).lo 1) ∧
    inside E i (takeRight R L c x) (F ∩ (E.lines c).hi 1) := by
  obtain ⟨A,h,h'⟩ := h
  obtain ⟨l,r⟩ := h.cut c (min_le_right _ _)
  constructor
  · refine ⟨_,l,fun t ht z hz => ⟨h' t ht z hz.1,?_⟩⟩
    change ⟪(E.lines c).n,t⁻¹ • z⟫ ≤ (E.lines c).d * 1
    rw [real_inner_smul_right,mul_one,inv_mul_le_iff₀ (E.pos t ht),mul_comm]
    exact hz.2
  · refine ⟨_,r,fun t ht z hz => ⟨h' t ht z hz.1,?_⟩⟩
    change (E.lines c).d * 1 ≤ ⟪(E.lines c).n,t⁻¹ • z⟫
    rw [real_inner_smul_right,mul_one,le_inv_mul_iff₀ (E.pos t ht),mul_comm]
    exact hz.2

theorem product (h : inside E E.m x F) (k : inside E E.m y H)
    (u : inside E i x U) (v : inside E j y V) :
    inside E (i+j) (x*y) (possible F H U V {0}) := by
  let a := min i E.m
  let b := min j (E.m-a)
  have e : min (i+j) E.m = a+b := by unfold b a; omega
  obtain ⟨A,ha,fa⟩ := h
  obtain ⟨B,hb,fb⟩ := k
  obtain ⟨C,hc,fc⟩ := u
  obtain ⟨D,hd,fd⟩ := v
  unfold inside
  rw [e]
  have ab : a+b ≤ min E.m E.m := by omega
  refine ⟨_,Proves.product (a:=a) (b:=b) (ha.lower ab) (hb.lower ab) hc
    (hd.lower (by unfold b; omega)),?_⟩
  rintro t ht z ⟨l,r,rfl,hl,hr,h0⟩
  refine ⟨t⁻¹ • l,t⁻¹ • r,smul_add ..,fa _ ht _ hl,fb _ ht _ hr,?_⟩
  rcases h0 with h'|h'|⟨h₁,h₂⟩
  · exact Or.inl (fc _ ht _ h')
  · exact Or.inr (Or.inl (fd _ ht _ h'))
  · obtain rfl : l = 0 := h₁
    obtain rfl : r = 0 := h₂
    exact Or.inr (Or.inr (by simp))

theorem carry (h : inside E E.m x F) (v : inside E j y V) :
    inside E j (x*y) (possible F V ∅ V {0}) := by
  obtain ⟨A,ha,fa⟩ := h.top j
  obtain ⟨B,hb,fb⟩ := v
  refine ⟨_,Proves.product (a:=min j E.m) (b:=0) ha hb ha (.bottom y),?_⟩
  rintro t ht z ⟨l,r,rfl,hl,hr,_⟩
  exact ⟨t⁻¹ • l,t⁻¹ • r,smul_add ..,fa _ ht _ hl,fb _ ht _ hr,
    Or.inr (Or.inl (fb _ ht _ hr))⟩

theorem program {f : L → R} (h : inside E E.m (MvPolynomial.C f) F)
    {l r : ℝ} (hl : 0 < l) (hr : l ≤ r) (hK : Icc l r ⊆ E.K)
    (out : ∀ z ∈ F, z 0 ≠ 1) :
    Secured E.T E.p E.m f firstCoord (Icc l r) := by
  obtain ⟨A,h,k⟩ := h
  rw [min_self] at h
  let s : Plane →ₗ[ℝ] ℝ := innerₗ Plane !₂[1,0]
  have hs (z : Plane) : s z = z 0 := by
    change ⟪!₂[(1:ℝ),0],z⟫ = _
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
  have ok : clearOf A (Icc l r) s := by
    intro t ht z hz hz'
    rw [hs] at hz
    apply out _ (k t (hK ht) z hz')
    simp [hz, (E.pos t (hK ht)).ne']
  exact h.program hl hr ok

end inside

def within (E : Run R L X J) (i : ℕ) (F : Set Plane) : Submodule R (Form R L) where
  carrier := {x | inside E i x F}
  zero_mem' := inside.zero _ _ _
  add_mem' h k := (inside.add h k).mono (union_subset Subset.rfl Subset.rfl)
  smul_mem' r _ h := inside.smul h r



end Tables
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
