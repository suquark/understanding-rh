module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Displacement
public import RH.Geometry.Grid.Plane

/-!
## Scaffold

Labels per bin, covering boundary pins as well as hidden sites,
repeated. The excess over the cost of the pins at the current price
bounds the distance from each hidden site to its bin's pin. This is the role of the
repetition.

Also here: preparation of the neighborhood and device.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Finset Filter Topology
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)

/-- Surface scale. -/
def J (ι : Type) [Fintype ι] (r b : Batch) := N r b ^ (Fintype.card ι - 1)

/-- Total label count divided by J. -/
def budget (ι : Type) [Fintype ι] (r : Batch) := Fintype.card (Cell ι r) * r.side

lemma J_pos (ι : Type) [Fintype ι] (r b : Batch) : 0 < J ι r b := pow_pos (N_pos ..) _

lemma tiles [Nonempty ι] : Fintype.card (Tile ι r b) = N r b * J ι r b := by
  unfold Tile
  rw [Fintype.card_coe, card_grid, J, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]

abbrev Slots (ι : Type) [Fintype ι] (r b : Batch) :=
  Cell ι r × Fin (r.side * J ι r b)

variable (K ι)

abbrev scaffold : Raw K (Sites ι r b) :=
  Raw.pi fun s : Slots ι r b => Raw.label K (span b s.1) (Fin 2)

lemma factors : BinaryProduct (scaffold K ι r b).obj (budget ι r * J ι r b) := by
  refine ⟨Slots ι r b, inferInstance, ?_,
    fun s => (Raw.label K (span b s.1) (Fin 2)).obj, Raw.pi_obj _,
    fun s => ⟨_,inferInstance,span b s.1,rfl⟩⟩
  simp only [Slots, Fintype.card_prod,Fintype.card_fin,budget,mul_assoc,le_refl]

abbrev device [Nonempty ι] : Device K ι (Boundary ι r) where
  N := N r b
  J := J ι r b
  Npos := N_pos ..
  Jpos := J_pos ..
  Tile := Tile ι r b
  card := tiles ..
  X := Hidden ι r b
  tile := place
  scaffold := scaffold K ι r b
  live := by
    unfold scaffold
    rw [Raw.pi_obj]
    exact prod_ne_zero_iff.mpr fun _ _ => Raw.label_ne _ _ _

variable {K ι r b}

/-- A fixed boundary tensor whose cost at every price is the pin expense divided by J. -/
def pinTable (K ι : Type) [Field K] [Fintype ι] (r : Batch) : Obj K (Boundary ι r) :=
  (∏ c : Cell ι r, (Raw.label K (pins c) (Fin 2)).obj)^r.side

/-! ### Smoothing controls prices -/

def stencil {ι X : Type} (g : Mesh ι X) (x : ι → ℕ) : ι → X :=
  fun i => g (x + step i 1)

variable {X : Type}

/-- Fill in hidden positions. -/
def fill (b) (A : Boundary ι r → X) (g : Mesh ι X) : Sites ι r b → X :=
  Sum.elim A (fun x => g x.val)

end OAI.NumberTheory.Transcendence.Schanuel.Cube
