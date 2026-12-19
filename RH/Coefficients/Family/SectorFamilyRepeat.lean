module
public import RH.Coefficients.Sectors.Axes
public import RH.Coefficients.Grading.SectorFamilyPower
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
variable (a : Graded K L X I)

include huv in
theorem repeat_sector (m n : ℕ) (d : Deg X I) (h : a.sector n d ≠ 0) :
    a.sector (m*n) (m • d) ≠ 0 ∧
    ∀ᶠ u in G, (m:ℝ)*r.seen (a.sectorView n d) (a.sector n d) u ≤
      r.seen (a.sectorView (m*n) (m • d)) (a.sector (m*n) (m • d)) u := by
  let join (w : Fin m → Word n d) : Word (m * n) (m • d) :=
    ⟨fun i => let j := finProdFinEquiv.symm i; w j.1 j.2, by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp⟩
  let E : (Fin m → (Fin n → L) × Word n d) ≃ (Fin (m * n) → L) × (Fin m → Word n d) :=
    { toFun := fun x => (fun i => let j := finProdFinEquiv.symm i; (x j.1).1 j.2,
                         fun j => (x j).2)
      invFun := fun y j => (fun k => y.1 (finProdFinEquiv (j,k)), y.2 j)
      left_inv := fun x => by ext j k <;> simp
      right_inv := fun y => Prod.ext (funext fun i => congrArg y.1
        (finProdFinEquiv.apply_symm_apply i)) rfl }
  let B := Layout.pi fun _ : Fin m => a.wordLayout n d
  let V := a.label.center.pow (m*n)
  let T := fun z : (Fin (m * n) → L) × (Fin m → Word n d) =>
    a.sector (m*n) (m • d) (z.1, join z.2)
  have hv : (V.prod B.view).comap E = (a.sectorView n d).pow m := by
      rw [a.sectorView_eq]
      ext s x y
      constructor
      · intro h j
        exact ⟨fun k => by simpa only [E, View.rel_comap, Equiv.coe_fn_mk, Equiv.symm_apply_apply] using h.1 (finProdFinEquiv (j,k)), h.2 j⟩
      · intro h
        refine ⟨fun i => ?_, fun j => (h j).2⟩
        let j := finProdFinEquiv.symm i
        exact (h j.1).1 j.2
  have ht (x) : tpow (a.sector n d) m x = T (E x) := by
      dsimp only [T]
      rw [sector_apply, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
      simp only [E, join, tpow, tpi, sector_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  have hj : B.Local (a.wordLayout (m*n) (m • d)) join := by
    change ((a.wordLayout (m*n) (m • d)).view.comap join ≤ (a.wordLayout n d).view.pow m)
    rw [a.view_wordLayout, a.view_wordLayout]
    intro s x y h i
    let j := finProdFinEquiv.symm i
    exact h j.1 j.2

  have nz : a.sector (m*n) (m • d) ≠ 0 := by
    intro gone
    have eq : tpow (a.sector n d) m = 0 := by
      funext x
      rw [ht]
      unfold T
      rw [gone]; rfl
    exact tpow_ne_zero h m eq

  refine ⟨nz,?_⟩
  have q := r.view_pull huv V (a.sector (m*n) (m • d)) T hj (fun _ _ => rfl)
  filter_upwards [q,r.view_equiv huv E hv ht,r.view_pow huv _ _ (sector_live a h) m] with u le eq pow
  rw [←eq,pow,←a.sectorView_eq (m*n),r.view_live _ _ (sector_live a nz),
    WithBot.coe_le_coe] at le
  exact le

include huv in
theorem later (ξ : a.LiveTest) (N : ℕ) (hN : 0 < N) (dvd : ξ.val.1 ∣ N) :
    ∃ y : a.LiveTest, y.val.1 = N ∧ ∀ᶠ u in G, r.grade a ξ u ≤ r.grade a y u := by
  rcases ξ with ⟨⟨n,d⟩,hn,hd⟩
  let m := N/n
  have eq : m*n = N := Nat.div_mul_cancel dvd
  have hp : 0 < m*n := eq.symm ▸ hN
  obtain ⟨ne,le⟩ := r.repeat_sector huv a m n d hd
  refine ⟨⟨⟨m*n,m • d⟩,hp,ne⟩,eq,?_⟩
  filter_upwards [le] with u lu
  simp only [grade,map_nsmul,nsmul_eq_mul]
  rw [le_div_iff₀ (by exact_mod_cast hp),Nat.cast_mul,mul_comm (m:ℝ),←mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast hn.ne'),mul_comm, mul_add]
  exact add_le_add lu le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
