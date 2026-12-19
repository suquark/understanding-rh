import RH.Geometry.Reflection.Rows.Mesh
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
variable {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open Capacity
namespace Vertical
variable {X : Type} [DecidableEq X]

set_option maxHeartbeats 1300000 in
theorem grid (cat : Curvature K) {S : Finset Plane} (hs : Controls S) (M : ℝ) (hm : 0 ≤ M)
    (bad : M < 1) :
    ∃ (r δ t ε : ℝ) (n : ℕ), NoGrid K S (requests S r δ t ε n) M := by
  let r := (1-M)/8
  have hr : 0 < r := by unfold r;linarith
  have cap : r ≤ 1/8 := by unfold r;linarith
  have gap : M + 8*r = 1 := by unfold r;ring
  obtain ⟨ε,he,he1,strip⟩ := strip_increment hs hr
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (r^2*ε))
  have hn' : 0 < (n:ℝ) := (by positivity : 0 < 2 / (r^2*ε)).trans hn
  have pos : 0 < n := by exact_mod_cast hn'
  let δ := r / (n:ℝ)
  have hd : 0 < δ := div_pos hr hn'
  have hdn : δ * n = r := div_mul_cancel₀ _ hn'.ne'
  have hdr : δ ≤ r := div_le_self hr.le (by exact_mod_cast pos)
  let t := δ*ε
  have ht : 0 < t := mul_pos hd he
  have tr : t ≤ r := (mul_le_of_le_one_right hd.le he1).trans hdr
  have rt : 0 < r*t := mul_pos hr ht
  have small : r*t ≤ r := mul_le_of_le_one_right hr.le (by linarith)
  obtain ⟨v,v₀,hv⟩ := exists_rat_btwn (by positivity : 0 < r*t/8)
  have v₁ : (v:ℝ) ≤ 1 := by linarith
  let e := (v:ℝ)*(r*t)/2
  have ep : 0 < e := by unfold e; positivity
  have fee : e ≤ r*t := by unfold e;linarith only [mul_le_mul_of_nonneg_right v₁ rt.le,rt]
  refine ⟨r,δ,t,ε,n,?_⟩
  intro X _ _ F _ law bd f o sample
  obtain ⟨d,w,ok,s,up,chord,mid⟩ := extend cat law bd sample
    (t:=t) ⟨ht.le,by linarith⟩ ep (v:=v) ⟨by exact_mod_cast v₀.le, by exact_mod_cast v₁⟩
  let a := basePoint r δ
  let h : Plane → X ⊕ X := Sum.inl ∘ f
  let z : X ⊕ X := .inl o
  let g (j : ℤ) := d z (h (a j))^2
  let A := 2*(r*t)
  have big : 8 < 2*A*(n:ℝ)^2 := by
    have large := (div_lt_iff₀ (by positivity : 0 < r^2*ε)).mp hn
    unfold A t
    calc
      _ < 4*((n:ℝ)*(r^2*ε)) := by linarith only [large]
      _ = _ := by linear_combination -4*(n:ℝ)*r*ε*hdn
  have size (i : ℤ) (hl : -(n:ℤ) ≤ i) (hu : i ≤ (n:ℤ)) : ‖a i‖ ≤ 2*r := by
    have bound : |(i:ℝ)*δ| ≤ r := mesh_bound pos hr hl hu
    simp [a,basePoint,EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_le_iff]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) bound 2
    rw [sq_abs] at h2
    exact ⟨hr.le,by linarith only [h2,sq_nonneg r]⟩
  have mem (i : ℤ) (hl : -(n:ℤ) ≤ i) (hu : i ≤ (n:ℤ)) :
      row S (a i) δ t ε ⊆ requests S r δ t ε n := fun _ hq =>
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_Icc.mpr ⟨hl,hu⟩,hq⟩
  have goal : d z (h tip) ≤ M := s.goal
  have bound (i : ℤ) (hl : -(n:ℤ) ≤ i) (hu : i ≤ (n:ℤ)) :
      d z (h (a i)) ≤ 2 := by
    have h₁ : d (h tip) (h (a i)) = dist tip (a i) :=
      s.pair ok tip (a i) (mem i hl hu (by simp [row]))
    have h₂ := dist_triangle tip 0 (a i)
    rw [dist_zero_right,norm_tip,dist_zero_left] at h₂
    linarith only [h₁,h₂,goal,ok.metric.triangle z (h tip) (h (a i)),size i hl hu,gap,hr]
  have top (i : ℤ) (hl : -(n:ℤ) ≤ i) (hu : i ≤ (n:ℤ)) : g i ≤ 4 :=
    (pow_le_pow_left₀ (Rows.dNonneg ok.metric z _) (bound i hl hu) 2).trans_eq (by norm_num)
  have vert (i : ℤ) (hl : -(n:ℤ) ≤ i) (hu : i ≤ (n:ℤ)) :
      d z (h (a i+t • tip))^2 + 3*(r*t) ≤ g i :=
    vertical ok s hr cap ht tr gap fee up (a i) (size i hl hu) (mem i hl hu)
  suffices diff : ∀ i : ℤ, -(n:ℤ) < i → i < (n:ℤ) →
      2*g i + 2*A ≤ g (i+1) + g (i-1) by
    have nn : 0 ≤ g 0 := sq_nonneg _
    linarith only [endpoints g diff,top n (by omega) le_rfl,top (-n) le_rfl (by omega),big,nn]
  intro i hl hi
  have lo : 2*g i ≤ d z (h (a (i+1)+t • tip))^2 + d z (h (a (i-1)+t • tip))^2 + 2*(r*t) :=
    step ok s ⟨_,hs.origin⟩ rfl v₀ (by linarith only [hv]) (by unfold e; linarith only [])
      chord i (mem i hl.le hi.le) (strip (a i) (mesh_bound pos hr hl.le hi.le) rfl δ hd)
      (bound i hl.le hi.le) _ (mid (f (a i)))
  unfold A
  linarith only [lo,vert (i+1) (by omega) (by omega),vert (i-1) (by omega) (by omega)]

end Vertical
end FiniteReflection
