module
public import RH.Supplement.Certificates.Tables.SheetFactor

/-! Read every factor from the matrix. A kernel represents the
matrix exactly if multiplying the factors recovers every entry. -/
@[expose]public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
namespace Certified.RationalRead.Slice

def location (S : Finset Grid) : Fin S.card → Grid :=
  letI : LinearOrder Grid := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  S.orderEmbOfFin rfl

theorem product_location (S : Finset Grid) (f : Grid → ℚ) :
    ∏ i, f (location S i) = ∏ s ∈ S, f s := by
  let _ : LinearOrder Grid := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let e := (S.orderIsoOfFin rfl).toEquiv
  calc
    _ = ∏ i : ↥S, f i.val := Equiv.prod_comp e (fun i : ↥S => f i.val)
    _ = _ := by simpa only [Finset.attach_eq_univ] using Finset.prod_attach S f

variable (x y : RawCode)

abbrev Matrix := Fin x.n × Fin y.n → ℚ
def active := support x ∪ support y

def same (s : Grid) (i j : Fin x.n × Fin y.n) :=
  rel x s i.1 j.1 && rel y s i.2 j.2

theorem covers : ∀ s ∈ (x.layout.prod y.layout).supp, s ∈ active x y := by
  intro s hs
  rw [active,Finset.mem_union,support_iff,support_iff]
  exact (x.layout.supp_prod y.layout) hs

theorem same_iff (s : Grid) (i j : Fin x.n × Fin y.n) :
    same x y s i j = true ↔ (x.layout.prod y.layout).rel s i j := by
  rw [same,Bool.and_eq_true,rel_iff,rel_iff]
  rfl

variable (c : Matrix x y)

def index := (List.finRange x.n).flatMap fun i => (List.finRange y.n).map fun j => (i,j)
def pivot := (index x y).find? (fun b => decide (c b ≠ 0))

def extract : RationalRead.Kernel Grid (Fin x.n) (Fin y.n) :=
  let D := active x y
  match pivot x y c with
  | none => ⟨0,Fin.elim0,Fin.elim0,0⟩
  | some b => ⟨D.card,location D,
    fun j => ratio c D (same x y) b (location D j),c b⟩

theorem localOK : (extract x y c).localOK (rel x) (rel y) = true := by
  rw [Kernel.local_iff x.layout y.layout (rel x) (rel y) (rel_iff x) (rel_iff y)]
  unfold extract
  dsimp only
  cases pivot x y c with
  | none => exact fun j => Fin.elim0 j
  | some b => exact fun j => constant c _ _ _ (covers x y) (same_iff x y) b _

theorem recovered (ok : (x.layout.prod y.layout).Pure c) :
    (extract x y c).entry = c := by
  funext i
  unfold extract
  dsimp only
  cases h : pivot x y c with
  | none =>
    have z := List.find?_eq_none.mp h i (List.mem_flatMap.mpr ⟨i.1,List.mem_finRange _,
      List.mem_map.mpr ⟨i.2,List.mem_finRange _,rfl⟩⟩)
    rw [decide_eq_true_eq,not_not] at z
    simpa only [Kernel.entry,zero_mul] using z.symm
  | some b =>
    have nz : decide (c b ≠ 0) = true := List.find?_some (p:=fun i => decide (c i ≠ 0)) h
    rw [decide_eq_true_eq] at nz
    change c b * (∏ j, ratio c (active x y) (same x y) b (location (active x y) j) i) = c i
    rw [product_location (active x y) (fun j => ratio c (active x y) (same x y) b j i)]
    exact (expand c _ _ _ (covers x y) (same_iff x y) ok b nz i).symm

end Certified.RationalRead.Slice
end
