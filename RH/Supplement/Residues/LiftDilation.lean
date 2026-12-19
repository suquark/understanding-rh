module
public import RH.Supplement.Residues.LiftProduct
public import RH.Certificates.Moves.RawMove

/-! Exact rational dilations act on the original list of sites. Coincident
sites continue to use their original coordinates. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open PriceDescent RationalRead
attribute [local instance] nf pb

variable {p : ℕ} [Fact p.Prime]

def scaled (b : Lift p) (r : ℚ) : Lift p :=
  ⟨RawMove.dilate b.code r,b.integral,b.live⟩

theorem scaled_eq (b : Lift p) (r : ℚ) :
    (scaled b r).name.val =
      (Raw.of ((b.code.layout.map Survey.site).map ((r:ℝ) • ·))
        (modEntries p b.code)).obj := by
  refine Raw.obj_eq.mpr (.inl ⟨Equiv.refl (Fin b.code.n),?_,fun _ => rfl⟩)
  intro t i j hg y hy s hs k hk
  have site : Survey.site (r • s) = t :=
    (RawMove.site_scale r s).trans (by rw [hs]; exact hy)
  exact hg _ site k (congrArg (r • ·) hk)

def dilation (a : Lift p) (r : ℚ) : Request p :=
  Test.eq (value (scaled a r)) ((value a).mul r)

theorem dilates (q : Nat.Primes) (a : Lift q.val) (r : ℚ) (pos : 0 < r) :
    Work.trueFor q (dilation a r) := by
  intro δ h
  filter_upwards [(Work.localSheet q).scaledRead (a.code.layout.map Survey.site)
    (modEntries q.val a.code) (Rat.cast_pos.mpr pos)] with z hz
  have hi : Live.of (a.code.layout.map Survey.site) _ a.live = a.name :=
    rfl
  have ht : Live.of ((a.code.layout.map Survey.site).map ((r:ℝ) • ·))
      _ a.live = (scaled a r).name := Subtype.ext (scaled_eq _ _).symm
  rw [PriceDescent.read_of _ a.live,PriceDescent.read_of _ a.live,hi,ht] at hz
  let u := (Work.reference q).sheet.val z
  have hx : u (scaled a r).name = (r:ℝ) * u a.name :=
    WithBot.coe_eq_coe.mp hz
  rw [dilation,Test.eq_ok]
  change |u (scaled a r).name - (r:ℝ) * u a.name| ≤ δ
  rw [hx,sub_self,abs_zero]
  exact h.le

def lower (a b : Lift p) : Request p := Test.le (value b) (value a)

theorem decreases (q : Nat.Primes) (a b : Lift q.val) (h : a.name.val.Res b.name.val) :
    Work.trueFor q (lower a b) := by
  intro δ hd
  filter_upwards [(Work.reference q).sheet.restrict (x:=a.name) (y:=b.name) h] with z hz
  rw [lower,Test.le_ok]
  exact (sub_nonpos.mpr hz).trans hd.le

end ExactPrice.Residue.Room
end
