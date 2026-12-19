module
public import RH.Bounds.Lower.DemandBasic
public import RH.Geometry.Reflection.Probes.ComparisonSector
import all RH.Geometry.Reflection.Probes.ComparisonSector
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

variable {ι A : Type} [Finite ι] [Nonempty ι] [Finite A] [AddCommGroup A]
  {V W : View Plane E} {x : E → A} {s : ι → Finset Plane} {Y : E → k}

open Graded Panel
public lemma baseline_pow (A : Type) [Finite A] [AddCommGroup A] (s : ι → Finset Plane) (n : ℕ) :
    ∀ᶠ u in G, J.baseline (Fin n → A) s u = n * J.baseline A s u := by
  let e : (Fin n → Shares ι (fun _ : Unit => (0 : A))) ≃
      Shares ι (fun _ : Unit => (0 : Fin n → A)) :=
    { toFun := fun x => ⟨(), fun i j => (x j).part i, by
        funext j
        rw [finsum_apply (Set.toFinite _)]
        exact (x j).sum_part⟩
      invFun := fun y j => ⟨(), fun i => y.part i j, by
        rw [← finsum_apply (Set.toFinite _) j, y.sum_part]; rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

  let B := (⊥ : View Plane Unit).read (fun _ => (0:A)) s
  let C := (⊥ : View Plane Unit).read (fun _ => (0:Fin n → A)) s
  have h : C.comap e = View.pi (fun _ : Fin n => B) := by
    refine View.ext fun v x y => ?_
    constructor
    · rintro ⟨_,hc,hs⟩ j
      exact ⟨trivial,fun h => funext fun i => congrFun (congrFun (hc h) i) j,
             fun i h => congrFun (hs i h) j⟩
    · intro h
      exact ⟨trivial,fun hv => funext fun i => funext fun j => congrFun ((h j).2.1 hv) i,
             fun i hv => funext fun j => (h j).2.2 i hv⟩

  filter_upwards [J.center_comap C e e.surjective, J.center_pi (fun _ : Fin n => B)] with u l r
  change J.center C u = n * J.center B u
  rw [← l,h,r,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

variable {X I : Type} [Finite X] [Finite I]

public lemma graded_baseline (a : Graded k E X I) (z : E → A) (s : ι → Finset Plane) :
    J.toFamily.graded a + showRows G (fun _ : Unit => J.baseline A s) ≤
      J.toFamily.graded (a.read z s) := by
  rw [Family.graded,add_rows]
  apply Costs.of_le
  rintro ⟨⟨⟨n,d⟩,hn,nz⟩,_⟩
  let B := a.read z s
  let b := batch (n:=n) (D:=Word n d) z
  let e := interleave ι z n (Word n d)
  have h (j) : B.sector n d j = (a.sector n d ∘ Shares.base) (e j) := rfl
  have nb : B.sector n d ≠ 0 := by
    intro eq
    apply axis_live (ι:=ι) b nz
    funext y
    obtain ⟨j,rfl⟩ := e.surjective y
    exact (h j).symm.trans (congrFun eq j)
  refine ⟨⟨⟨n,d⟩,hn,nb⟩,?_⟩
  have hx : (a.sectorView n d).Has 0 b := by
    intro i j w
    exact congrArg (z ∘ ·) (funext fun l => (w.1 l).2 rfl)
  filter_upwards [J.weighted_baseline (J.freshCost_eq_value _) nz (a.sectorView_separates n d) hx s,
    J.baseline_pow A s n,J.toFamily.view_equiv (trivAV_ultra k) e
      (sectorView_read a z s n d).symm h] with u p q v
  have eq := congrArg (fun x : WithBot ℝ => x.unbotD 0) v
  change J.toFamily.seen (B.sectorView n d) (B.sector n d) u =
    J.toFamily.seen ((a.sectorView n d).read b s) (a.sector n d ∘ Shares.base) u at eq
  rw [q,← eq] at p
  change (J.toFamily.seen (a.sectorView n d) (a.sector n d) u + a.score d)/n +
    J.baseline A s u ≤ (J.toFamily.seen (B.sectorView n d) (B.sector n d) u + a.score d)/n + 0
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  rw [add_zero,div_add' _ _ _ pos.ne',div_le_div_iff_of_pos_right pos]
  linarith only [p]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
