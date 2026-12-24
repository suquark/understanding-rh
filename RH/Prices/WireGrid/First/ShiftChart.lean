module
public import RH.Prices.WireGrid.First.ShiftSum

/-! A finite table of rational wire prices. All indices include multiplicities.
The inner and outer lists use the same shifts in either order. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace FiniteStock.Shifts

abbrev Slots (ι : Type) (n : ℕ) := Index (ι × ι) n
abbrev Place (ι : Type) (n : ℕ) := Slots ι n × ι

structure Chart (ι I : Type) [Fintype ι] (n : ℕ) where
  site : Place ι n → Slots ι n → I
  left : ι × ι → I
  right : ι × ι → I
  wire : I → I → ℚ
  arms : ι × ι → ℚ
  upper : ι × ι → ℚ
  L : ℚ
  γ : ℚ
  pos : ∀ x y, 0 ≤ wire x y
  swap : ∀ j i x, site (j,x) i = site (i,x) j
  meet : ∀ (e : ι × ι) (j : Slots ι n), j e ≠ Fin.last n → ∀ i,
    site (j,e.2) i = site (cycle e j,e.1) i
  stretch : ∀ (e : ι × ι) (j : Slots ι n), j e = Fin.last n → ∀ i,
    wire (site (cycle e j,e.1) i) (site (j,e.2) i) ≤ (n+1:ℚ)*upper e
  total : ∀ (e : ι × ι) (j : Slots ι n), j e = Fin.last n → ∀ i,
    wire (site (cycle e j,e.1) i) (left e) + wire (site (j,e.2) i) (right e) ≤ arms e
  room : (n+1:ℚ)*γ + (∑ e, arms e) ≤ L
  dyadic : ∃ b : ℕ, n+1 = 2^b

namespace Chart
variable {ι I : Type} [Fintype ι] {n : ℕ}

def ends (R : Chart ι I n) :=
  (univ : Finset (ι × ι)).toList.map (fun e => (R.left e, R.right e))

def cell (R : Chart ι I n) (j i : Slots ι n) (x : ι) : I :=
  R.site (j,x) i

end Chart
end FiniteStock.Shifts
end
