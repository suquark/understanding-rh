module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Supply.Stable
public import RH.Prices.Layer.TreeFeed
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open TensorHeight TensorHeight.Checked Cube OneTarget
open scoped Classical

namespace Certified

open FiniteInput
namespace Query
variable {K I S X : Type} [Field K] [Fintype I] [NumberField K] [Rows K]
  [Finite S] [Fintype X] (a : Query K I S X)

/-- The only hypothesis about earlier comparisons is validity of the
finite child list. There is no price on the input side of a request. -/
theorem requests [Nonempty I] (old : a.m.Allows Menu.Allowed) :
    Menu.R a.panel.1 a.panel.2 := by
  rw [a.panel_eq]
  refine FiniteStock.feed a.shape (a.holds_rows old) a.k rfl rfl a.hn a.hz ((tax_iff a.u).mpr a.hu)
    (show (0:ℝ) ≤ a.r by exact_mod_cast a.hr)
    (IntPanel.radial_bounds a.m.u (Set.finite_range a.k).toFinset).1 (errors a.z a.e)
    a.split.closed ?_ (width X) (Nat.succ_le_succ (Nat.zero_le _)) a.represented a.stage a.cutoff_lt.le
  intro x hx
  rw [a.real_fees]
  exact ⟨(Obj.map a.k x.1,x.2-(a.radius:ℝ)),Finset.mem_image_of_mem _ hx,rfl,(sub_add_cancel ..).le⟩

end Query
end Certified

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
variable {K S : Type} [Field K]

/-- Each subtree supplies both the finite derivation needed for the price
test and its tensor-power consequence. The grid uses exactly those subtrees.
No test of an eventual inequality is required to recognize the tree. -/
theorem Derives.check {X Y : Menu K S} (h : Derives X Y) : Cert X Y := by
  induction h with
  | grid a ne old ih =>
    have ready : a.m.Allows Menu.Allowed := fun z hz => ⟨ne z hz, ih z hz⟩
    exact ⟨.grid a ne old, a.requests ready⟩
  | localMap h => exact .localMap h
  | plus L t g h V z v => exact .plus L t g h V z v
  | comp _ _ a b => exact .comp a b
  | extend z _ a => exact Cert.laws.mul_right z a
  | join _ _ a b => exact Cert.laws.sup_le a b
  | reduceAt r _ a => exact Cert.reduce r a
  | place _ A f off a => exact ⟨.place a.tree A f off, Menu.relocate a.sound f⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
