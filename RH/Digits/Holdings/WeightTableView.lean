-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Holdings.WeightTableScale
import RH.Digits.Tables.WeightTableFamily
import RH.Digits.Holdings.WeightHalfView
import RH.Digits.Holdings.WeightThreeSupport

/-! Only the scalar first piece is needed at W. The last
physical row and the lower cut use the same input at the origin. -/
noncomputable section
namespace UniformDigits.Weight.Table
open BinaryChoice (Geometry layout lo hi division at_origin vec plane)
open BinaryCompute (Params degree)
open OneFan (Point)
open OneCompute (Input Fan picks)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell View)
open scoped Classical

variable {v : Params} {I J : Type} {V : View Plane I}
  (G : Geometry (layout v))

/-- The first pieces at W allow every subsequent ordinary row to
compute its input there. The final cut still begins at the origin. -/
def store (v : Params) (n : ℕ) : Finset Plane :=
  if n < degree v then {vec (-(2 * (3 / RowGrid.gap (layout v))),0)} else ∅

def divideRow (w : I → Input) (k : ℕ) : View Plane I :=
  division (store v (k+1)) (Half.below G (k+1)) (Half.above G (k+1))
    (rowInput v w k) (fun i => (w i).pick k)

def rows (w : I → Input) : View Plane I :=
  View.join fun b : Fin (degree v) => divideRow G w b

def divideOut (w : I → Input) (t : I → Fan) : View Plane I :=
  thirds ∅ (G.down 0 (lo G.fan)) (G.up 0 (lo G.fan)) (G.down 0 (hi G.fan)) (G.up 0 (hi G.fan))
    (coefficient v w 0) (fun i => picks (t i) 0)

def outputs (w : I → Input) (t : I → Fan) : View Plane I :=
  divideOut G w t ⊔ Half.halfView v G w t

def records (w : I → Input) (t : I → Fan) : View Plane I :=
  G.inputs w ⊔ rows G w ⊔ outputs G w t

variable {G} {w : I → Input} {t : I → Fan}

theorem row_le (ord : rows G w ≤ V) {n : ℕ}
    (hn : n < degree v) :
    divideRow G w n ≤ V :=
  fun _ _ _ h => ord h ⟨n,hn⟩

theorem held_row (ord : rows G w ≤ V) {n : ℕ}
    (hn : 0 < n) (hr : n ≤ degree v) :
    V.center.HoldsOn (Cell.hull (∅ ∪ Half.below G n))
      (fun i => (Program.split v (w i) n).1) ∧
    V.center.HoldsOn (Cell.hull (∅ ∪ Half.above G n))
      (fun i => (Program.split v (w i) n).2) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have keep : division ∅ (Half.below G (b+1)) (Half.above G (b+1))
      (rowInput v w b) (fun i => (w i).pick b) ≤ V := by
    intro p i j h
    have old := row_le ord hr h
    exact ⟨fun hp => old.1 (Finset.mem_union_right _ (by simpa using hp)),old.2⟩
  exact BinaryChoice.outputs keep (at_origin _)

/-- The same finite list of copies gives the hypotheses of both tag
propagation and recovery, without requiring the ambient view to be exact. -/
def holds {H : PositiveRead.Rules Cell I (v.q : ℤ)}
    (G : Geometry (layout v)) (ord : records G w t ≤ V)
    (support : ∀ U p, H.support U p = U.support (vec p))
    (read : ∀ {U : Cell} {x : I → ℤ}, V.center.HoldsOn U.vertices x → H.read U x) :
    Holds v (BinaryChoice.Order.chart G.forward (plane V H support read)) w t where
  fan := G.fan
  Ux := Cell.hull G.X
  Uy := Cell.hull G.Y
  left := Geometry.x_le (le_trans le_sup_left (le_trans le_sup_left ord))
  right := Geometry.y_le (le_trans le_sup_left (le_trans le_sup_left ord))
  label := Geometry.label_le (le_trans le_sup_left (le_trans le_sup_left ord))
  xoff := G.held_left support
  yoff := G.held_right support
  U n := Cell.hull (∅ ∪ Half.below G n)
  W n := Cell.hull (∅ ∪ Half.above G n)
  low _ hn hr := (held_row (G := G) (le_trans le_sup_right (le_trans le_sup_left ord)) hn hr).1
  west n hn hr := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have old : rows G w ≤ V := le_trans le_sup_right (le_trans le_sup_left ord)
    have stored := BinaryChoice.choice (row_le old hr.le)
    rw [store, ite_eq_left (show b+1 < degree v from hr), Cell.hull_singleton] at stored
    rw [Tape.Geometry.W,BinaryChoice.Order.chart_axis]
    exact stored.map Int.ofNat
  high _ hn hr := (held_row (G := G) (le_trans le_sup_right (le_trans le_sup_left ord)) hn hr).2
  below _ hn hr := Half.held_below G support hn hr
  above _ hn hr := Half.held_above G support hn hr
  lower := chord G _ (Nat.zero_le 1)
    (le_trans le_sup_right (le_trans le_sup_left (le_trans le_sup_right ord))) support read
  upper := chord G _ (Nat.zero_le 1)
    (le_trans le_sup_left (le_trans le_sup_left (le_trans le_sup_right ord))) support read
  final := chord G _ (a:=1) le_rfl
    (le_trans le_sup_right (le_trans le_sup_right ord)) support read

end UniformDigits.Weight.Table
end
