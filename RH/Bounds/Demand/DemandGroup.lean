module
public import RH.Geometry.Reflection.Pages.CopyRestriction
public import RH.Geometry.Sharing.Lanes.PaperDemand
public import RH.Prices.Places.Family.P13Finite
public import RH.Tensor.Layout.Geometry

/-! A single packet of k² independent copies. The input diagonal
    pays for both the enlarged table and a reusable old diagonal. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K]

open SquareCopy OAI.NumberTheory.ExtendedRiemannHypothesis.GridReveal
variable {P Q A X : Type} [Fintype P] [Nonempty P] [Fintype Q]
    [Finite X] [Finite A] [Nonempty A] [DecidableEq A]

def attached (L : Layout Plane X) (T : X → K) (x : X → A) (b : Q → Plane) :=
  Raw.of (L.prod (Layout.shared b A))
    (fun z => if ∀ i, z.2 i = x z.1 then T z.1 else 0)

omit [Nonempty A] in
lemma live {Q : Type} [Fintype Q] (L : Layout Plane X) (T : X → K) (x : X → A) (b : Q → Plane)
    (h : T ≠ 0) :
    (attached L T x b).obj ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  apply Raw.obj_ne.mpr
  intro fail
  have e := congrFun fail (j,fun _ => x j)
  change (if ∀ _ : Q, x j = x j then T j else 0) = 0 at e
  rw [ite_eq_left (fun _ => rfl)] at e
  exact hj e

set_option maxHeartbeats 640000 in
theorem packet (L : Layout Plane X) (T : X → K) (x : X → A) (a : P → Plane) (b : Q → Plane)
    (hx : ∀ i : P, ∀ j l, T j ≠ 0 → T l ≠ 0 → L.rel (a i) j l → x j = x l)
    (k : ℕ) (hk : 0 < k) :
    ∃ I : Type, ∃ _ : Finite I, ∃ _ : Nonempty I,
      Nat.card I ≤ (Nat.card A)^(k*k) * (overhead (Fintype.card P + Fintype.card Q + 1) (Nat.card A))^k ∧
      ((Raw.of L T).obj^(k*k) * (Raw.label K (Sum.elim a b) I).obj).Res
        ((attached L T x b).obj^(k*k) * (Raw.label K a A).obj^(k*k)) := by
  let n := k*k
  let J := Fin n → A
  let := Fintype.ofFinite A
  have pos : 0 < Nat.card A := Nat.card_pos
  obtain ⟨p,hp,hs,hK⟩ := radix (trivAV_ultra K)
  let r := Fintype.card P + Fintype.card Q + 1
  have hr : 0 < r := Nat.succ_pos _
  let m := (Nat.card A)^k
  have hm : 0 < m := by positivity
  let e := Nat.log p (r*m)
  let N := p^(e+1)
  let I := Ticket P Q k m N
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero N := ⟨(pow_pos hp.pos _).ne'⟩
  have : Nonempty I := by unfold I Ticket SquareCopy.Batch Tone SquareCopy.Row; infer_instance
  have : Finite I := by unfold I Ticket SquareCopy.Batch Tone SquareCopy.Row; infer_instance
  have hrange : r*m < N ∧ N ≤ 3*(r*m) := power_range hp hs (Nat.mul_pos hr hm)
  have hN : (Fintype.card P + Fintype.card Q) * m < N :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hrange.1
  have word : Nonempty (J ↪ Word k m) := by
    apply Function.Embedding.nonempty_of_card_le
    simp [J,n,m,Word,Nat.card_eq_fintype_card,pow_mul]
  obtain ⟨v⟩ := word
  refine ⟨I,‹Finite I›,‹Nonempty I›,SquareCopy.count hk pos hrange.2,?_⟩
  let j (z : Fin n → X) : J := fun d => x (z d)
  have nj (z : Fin n → X) (h : tpow T n z ≠ 0) (d : Fin n) : T (z d) ≠ 0 := by
    rw [tpow_apply] at h
    exact fun zz => h (Finset.prod_eq_zero (Finset.mem_univ d) zz)
  have localRead : ∀ i : P, ∀ y z, tpow T n y ≠ 0 → tpow T n z ≠ 0 →
      (L.pow n).rel (a i) y z → j y = j z :=
    fun i y z hy hz he => funext fun d => hx i _ _ (nj _ hy d) (nj _ hz d) (he d)
  let e' : (Fin n → X × (Q → A)) ≃ ((Fin n → X) × (Q → J)) :=
    ⟨fun z => (fun d => (z d).1,fun i d => (z d).2 i),fun z d => (z.1 d,fun i => z.2 i d),
      fun _ => rfl,fun _ => rfl⟩
  have eq : (attached L T x b).obj^n = (attached (L.pow n) (tpow T n) j b).obj := by
    rw [← Raw.power_obj, Raw.obj_eq]
    refine .inl ⟨e', fun _ _ _ h => ⟨fun d => (h d).1,fun i hi => funext fun d => (h d).2 i hi⟩,?_⟩
    intro z
    change (∏ d, if ∀ i, (z d).2 i = x (z d).1 then T (z d).1 else 0) =
      if ∀ i, (e' z).2 i = j (e' z).1 then ∏ d, T ((e' z).1 d) else 0
    simp only [Finset.prod_ite_zero,Finset.mem_univ,forall_const]
    apply if_congr _ rfl rfl
    exact ⟨fun h i => funext (fun d => h d i), fun h d i => congrFun (h i) d⟩
  rw [eq,Raw.label_pow,← Raw.power_obj,← Raw.prod_obj,← Raw.prod_obj,Obj.res_obj]
  exact transfer_raw (e:=e) (p:=p) v hN (by intro zero; simp [zero] at hK)
    (L.pow n) (tpow T n) j a b localRead

end Certified.Watch.Direct
end
