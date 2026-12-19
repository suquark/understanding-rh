module
public import RH.Bounds.Lower.DemandBasic
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open PriceDescent.Window
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
variable {Ω : Type*} {μ : Filter Ω}
open Function
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {ι : Type} [Finite ι] {E F : Type}
variable (V : View Plane E) (W : View Plane F)
variable (s : ι → Finset Plane)

variable {K : Type} [Field K] (p : Ice μ K)
variable [Finite A] [Finite B] [Finite C] [Nonempty ι]

private lemma baseline_zero_sum_paired (p : Ice μ K) (G : Type) [Finite G] [AddCommGroup G]
    (t : ι → Finset Plane) : ∀ᶠ z in μ, p.baseline G t z =
    Real.log (Nat.card G) * ((∑ᶠ i, (Profile.span (t i)).mass) - (Profile.mask t).mass) := by
  cases nonempty_fintype ι
  filter_upwards [p.freshCost_eq G t,p.freshCost_eq_value G t] with z h e
  rw [← sub_sub_cancel (Read.total G t) (p.baseline G t z), ← h, e, mul_sub]
  simp [Read.total, Read.value, finsum_eq_sum_of_fintype, Finset.mul_sum]

private lemma split_base_paired (pack : C × A ≃ B) :
    ∀ᶠ z in μ, p.baseline B s z = p.baseline A s z + p.baseline C s z := by
  have card : Nat.card (C × A) = Nat.card B :=
    Nat.card_congr pack
  filter_upwards [baseline_zero_sum_paired p B s,baseline_zero_sum_paired p A s,baseline_zero_sum_paired p C s] with z b a c
  rw [b,a,c, ← card, Nat.card_prod, Nat.mul_comm,
    Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
      (Nat.cast_pos.mpr Nat.card_pos).ne', add_mul]

/-- Split each letter into two columns. The only compatibility required is
that the prescribed total becomes a lower sum followed by a second sum
depending on the lower tuple. -/
lemma split_table_paired [Finite E] [Nonempty E] [Finite F] [Nonempty F]
    (x : E → C) (y : E → (ι → C) → F → A) (z : E × F → B) (pack : C × A ≃ B)
    (legal : ∀ e d (l : ι → C) (r : ι → A), (∑ᶠ i, pack (l i,r i)) = z (e,d) ↔
      (∑ᶠ i, l i) = x e ∧ (∑ᶠ i, r i) = y e l d) :
    let u := fun a : Shares ι x × F => y a.1.base a.1.part a.2
    ∀ᶠ b in μ, p.maskCost V x s b + p.maskCost ((V.read x s).prod W) u s b =
      p.maskCost (V.prod W) z s b := by
  intro u
  let zip : Shares ι u → Shares ι z := fun t => {
    base := (t.base.1.base,t.base.2)
    part i := pack (t.base.1.part i,t.part i)
    sum_part := (legal _ _ _ _).mpr ⟨t.base.1.sum_part,t.sum_part⟩
  }
  have onto : Surjective zip := by
    intro t
    let a i := pack.symm (t.part i)
    have h (i) : pack ((a i).1,(a i).2) = t.part i := pack.apply_symm_apply _
    have ⟨l,r⟩ := (legal t.base.1 t.base.2 (fun i => (a i).1) (fun i => (a i).2)).mp
      ((finsum_congr h).trans t.sum_part)
    exact ⟨⟨(⟨t.base.1,_,l⟩, t.base.2), _, r⟩, Shares.ext rfl (funext h)⟩
  have views :
      ((V.read x s).prod W).read u s = ((V.prod W).read z s).comap zip := by
    have decode {c d : C} {a b : A} (eq : pack (c,a) = pack (d,b)) : c = d ∧ a = b :=
      Prod.mk.inj (pack.injective eq)
    ext _ z z'
    constructor
    · rintro ⟨⟨⟨hv,h0,hs⟩,hw⟩,h1,ht⟩
      refine ⟨⟨hv,hw⟩,fun e => funext fun i => ?_, fun i hi' => ?_⟩
      · exact congrArg₂ (fun c a => pack (c,a)) (congrFun (h0 e) i) (congrFun (h1 e) i)
      · exact congrArg₂ (fun c a => pack (c,a)) (hs i hi') (ht i hi')
    · rintro ⟨⟨hv, hw⟩, h0, hz⟩
      refine ⟨⟨⟨hv, ?_, ?_⟩, hw⟩, ?_, ?_⟩
      · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).1
      · exact fun i hi' => (decode (hz i hi')).1
      · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).2
      · exact fun i hi' => (decode (hz i hi')).2
  unfold Ice.maskCost
  filter_upwards [p.center_comap ((V.prod W).read z s) _ onto,
      p.center_prod (V.read x s) W, p.center_prod V W,split_base_paired s p pack] with z a b c d
  rw [views,a,b,c,d]
  abel

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
