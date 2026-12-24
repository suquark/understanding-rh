module
public import RH.Prices.WireGrid.Direct.DirectFunding
public import RH.Prices.WireGrid.Second.CableCharge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The terminal net is billed by permutation. We have already connected
the internal bits. Thus charging the two visible ends here requires
only their separate lists of prices. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Finset
open scoped Classical Pointwise
namespace FiniteStock.Shifts.Second.Cable
open Direct
variable {K ι I T S : Type} [Field K] [NumberField K] [TensorHeight.Rows K]

section
variable {D P : Type} [Fintype P] {d : Tariff K S} {g : P → T → S} {r : ℚ}

lemma fixed_prod (s : Finset D) (X : D → Obj K T) (fee : D → ℝ)
    (paid : ∀ j, Funded d g r (X j) (fee j)) :
    Funded d g r (∏ j ∈ s, X j) (∑ j ∈ s, fee j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Funded.one (d:=d) (χ:=g) (r:=r) (T:=T))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (paid i).mul ih

lemma choices (s : Finset D) (X : D → Menu K T) (c : ℝ)
    (paid : ∀ j, ∀ y ∈ X j, Funded d g r y c) :
    ∀ y ∈ ∏ j ∈ s, X j, Funded d g r y (s.card*c) := by
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    rw [prod_empty,Menu.mem_one] at hy
    simpa only [hy,card_empty,Nat.cast_zero,zero_mul] using
      (Funded.one (d:=d) (χ:=g) (r:=r) (T:=T))
  | @insert i s hi ih =>
    intro y hy
    rw [prod_insert hi] at hy
    obtain ⟨a,ha,b,hb,rfl⟩ := hy
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (paid i a ha).mul (ih b hb)

end

variable [Fintype ι] [Nonempty ι] [Fintype I] {m n h : ℕ} (t : Ticket K ι I n)
  (A : Arms ι I) (f : Base ι I → S) {W : Menu K I}

local notation "reading" => (χ (m:=m) f)
local notation "budget" => (tariff t.fixed A f)
local notation "pin" => (fun v => Sum.inl (f (Sum.inr v)) : Far.End ι → S ⊕ Y ι I m)

lemma bit_cost (c : Cell ι m) (π : Perms ι m) (x : I) (v : Far.End ι) :
    Funded budget reading t.r (bit K (put S t.table (c,π) x) (pin v))
      (arm t.table A c x v + t.r) :=
  of_bit budget reading _ _ le_rfl (connector t.fixed A f c π x v)

lemma plugs_cost (π : Perms ι m) :
    Funded budget reading t.r (plugs K t.table (fun c => put S t.table (c,π)) pin)
      ((lanes ι m:ℝ) * ∑ e, chargePair t A m e) := by
  unfold plugs
  rw [mul_sum]
  refine fixed_prod _ _ _ (fun e => ?_)
  rw [show lanes ι m = Fintype.card (Face e m) from (card_face e m).symm,
    ← card_univ,← nsmul_eq_mul,← sum_const]
  refine fixed_prod _ _ _ (fun j => ?_)
  have a := bit_cost t A f (line e j 0) π (t.table.left e) (e,false)
  have b := bit_cost t A f (line e j (Fin.last m)) π (t.table.right e) (e,true)
  exact (a.mul b).more (by unfold chargePair; linarith only [arms_add t.table A e j])

def batch (R : Chart ι I n) (W : Menu K I) (h : ℕ) (f : Base ι I → S) (π : Perms ι m) :=
  let g := fun c => put S R (c,π)
  let a := fun v => (Sum.inl (f (Sum.inr v)) : S ⊕ Y ι I m)
  (Menu.single (plugs K R g a) (plugs_ne K R g a))^h * ∏ c, Menu.map (g c) W

lemma one_cost (hpos : 0 < h) (π : Perms ι m)
    (each : ∀ c : Cell ι m, ∀ y ∈ W,
      Funded budget reading t.r (Obj.map (put S t.table (c,π)) y) (h*(t.table.L:ℝ))) :
    ∀ y ∈ batch t.table W h f π, Funded budget reading t.r y (totalCost t A h m) := by
  have one (c : Cell ι m) (y) (hy : y ∈ Menu.map (put S t.table (c,π)) W) :
      Funded budget reading t.r y (h*(t.table.L:ℝ)) := by
    obtain ⟨z,hz,rfl⟩ := Menu.mem_map.mp hy
    exact each c _ hz
  intro y hy
  unfold batch at hy
  dsimp only at hy
  rw [← SetLike.mem_coe,Menu.coe_mul,Menu.coe_pow,Menu.coe_single,Set.singleton_pow] at hy
  obtain ⟨u,hu,v,hv,rfl⟩ := hy
  rw [Set.mem_singleton_iff] at hu
  subst u
  have wires := (plugs_cost t A f π).pow hpos
  have inputs := choices univ _ _ one v hv
  apply (wires.mul inputs).more
  apply le_of_eq
  simp only [chargePair,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    card_cells,Nat.cast_mul,Nat.cast_add,Nat.cast_one,totalCost]
  ring

theorem cost (hpos : 0 < h)
    (each : ∀ c : Copy ι m, ∀ y ∈ W,
      Funded budget reading t.r (Obj.map (put S t.table c) y) (h*(t.table.L:ℝ))) :
    ∀ y ∈ ∏ π : Perms ι m, batch t.table W h f π, Funded budget reading t.r y
      ((Fintype.card (Perms ι m):ℝ)*totalCost t A h m) := by
  rw [←card_univ (α:=Perms ι m)]
  exact choices univ _ _ fun π => one_cost t A f hpos π (fun c => each (c,π))

end FiniteStock.Shifts.Second.Cable
end
