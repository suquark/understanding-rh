module
public import RH.Coefficients.Family.SectorFamilySplit
public import RH.Coefficients.Family.SectorFamilyRepeat
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

variable (huv : IsNonarchimedean v)
variable {L' Y J : Type} [Finite L'] [Finite Y] [Finite J]
  (a : Graded K L X I) (b : Graded K L' Y J)

open Panel

include huv in
theorem split_rate (n : ℕ) (hn : 0 < n) (d : Deg (X ⊕ Y) (I ⊕ J))
    (h : (a.prod b).sector n d ≠ 0) :
    ∀ᶠ u in G, r.grade (a.prod b) ⟨⟨n,d⟩,hn,h⟩ u =
      r.grade a ⟨⟨n,(split d).1⟩,hn,((r.split_sector huv a b n d).1.mp h).1⟩ u +
      r.grade b ⟨⟨n,(split d).2⟩,hn,((r.split_sector huv a b n d).1.mp h).2⟩ u := by
  filter_upwards [(r.split_sector huv a b n d).2 h] with u eq
  unfold seen at eq
  simp only [grade,eq,show (a.prod b).score d =
    a.score (split d).1 + b.score (split d).2 from rfl]
  ring

include huv in
theorem join_rate (n : ℕ) (hn : 0 < n) (d : Deg X I) (e : Deg Y J)
    (hd : a.sector n d ≠ 0) (he : b.sector n e ≠ 0) :
    ∃ y : (a.prod b).LiveTest, ∀ᶠ u in G, r.grade (a.prod b) y u =
      r.grade a ⟨⟨n,d⟩,hn,hd⟩ u + r.grade b ⟨⟨n,e⟩,hn,he⟩ u := by
  let f := split.symm (d,e)
  have eq : split f = (d,e) := split.apply_symm_apply _
  have h : (a.prod b).sector n f ≠ 0 := (r.split_sector huv a b n f).1.mpr
    (by rw [eq]; exact ⟨hd,he⟩)
  refine ⟨⟨⟨n,f⟩,hn,h⟩,?_⟩
  filter_upwards [r.split_rate huv a b n hn f h] with u hu
  refine hu.trans (congrArg₂ (· + ·) ?_ ?_)
  · apply congrArg (fun x => r.grade a x u)
    apply Subtype.ext
    exact congrArg (fun z => Sigma.mk (β:=fun _ : ℕ => Deg X I) n z) (congrArg Prod.fst eq)
  · apply congrArg (fun x => r.grade b x u)
    apply Subtype.ext
    exact congrArg (fun z => Sigma.mk (β:=fun _ : ℕ => Deg Y J) n z) (congrArg Prod.snd eq)

include huv in
theorem graded_prod : r.graded (a.prod b) = r.graded a + r.graded b := by
  rw [graded,graded,graded,add_rows,matchRows]
  constructor
  · apply Costs.of_le
    rintro ⟨⟨n,d⟩,hn,h⟩
    obtain ⟨ha,hb⟩ := (r.split_sector huv a b n d).1.mp h
    refine ⟨(⟨⟨n,(split d).1⟩,hn,ha⟩,⟨⟨n,(split d).2⟩,hn,hb⟩),?_⟩
    filter_upwards [r.split_rate huv a b n hn d h] with u hu
    exact le_of_eq (hu.trans (add_zero _).symm)
  apply Costs.of_le
  rintro ⟨x,y⟩
  let n := x.val.1 * y.val.1
  have hn := Nat.mul_pos x.property.1 y.property.1
  obtain ⟨⟨⟨l,d⟩,hl,hd⟩,el,lu⟩ := r.later huv a x n hn (dvd_mul_right _ _)
  obtain ⟨⟨⟨k,e⟩,hk,he⟩,ek,ku⟩ := r.later huv b y n hn (dvd_mul_left _ _)
  change l = n at el
  change k = n at ek
  subst l k
  obtain ⟨z,hz⟩ := r.join_rate huv a b n hn d e hd he
  refine ⟨z,?_⟩
  filter_upwards [lu,ku,hz] with u hl' hk' hu
  rw [add_zero,hu]
  exact add_le_add hl' hk'

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
