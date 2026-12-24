import Supplement.Sector.TicketInput
import RH.Bounds.PrimePowers.Readout.SinglePlan
import RH.Bounds.PrimePowers.Readout.BinaryRows
import RH.Primes.Bands.BinaryIntervals

/-! The bit comes first. An input bit gets one row per rational interval
of its integer signal. An output bit always gets exactly one row. -/
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open UniformDigits UniformDigits.BinaryCompute UniformDigits.Whole.End
open UniformDigits.BinomialRead

namespace TicketAmounts
variable (v : Params) (n : ℕ) (T : Restart.Table)

def cells (i : BinaryAngles.Idx v n) : Restart.Table :=
  if (atPosition v i.1).e = 1 then
    T.image fun z => (z.1/(2*v.m), z.2/(2*v.m))
  else
    let s := ((32:ℚ)*v.m*(v.b:ℚ)^3)⁻¹
    {(s,2*s)}

abbrev Bit (w : ℕ) := (Σ i : BinaryAngles.Idx v n, Fin (atPosition v i.1).e) ⊕ Fin n × Fin w

def Fiber (w : ℕ) : Bit v n w → Type
  | .inl p => ↥(cells v n T p.1)
  | .inr _ => Unit

instance fiberFinite (w : ℕ) (i) : Fintype (Fiber v n T w i) := by
  cases i <;> simp only [Fiber] <;> infer_instance

instance fiberDec (w : ℕ) (i) : DecidableEq (Fiber v n T w i) := by
  cases i <;> simp only [Fiber] <;> infer_instance

instance fiberCode (w : ℕ) (i) : Encodable (Fiber v n T w i) := by
  cases i <;> simp only [Fiber] <;> infer_instance

abbrev Axis (w : ℕ) := Σ i : Bit v n w, Fiber v n T w i

def values (w : ℕ) {L : Type} (x : BinaryAngles.Idx v n → L → ℤ) (y : Fin n → L → ℤ)
    (a : Axis v n T w) : L → ℤ :=
  Sum.elim (fun p => x p.1) (fun p => y p.1) a.1

def number (w : ℕ) (a : Axis v n T w) : ℕ :=
  Sum.elim (fun p => p.2.val) (fun p => p.2.val) a.1

example (w : ℕ) : Fintype (Axis v n T w) := inferInstance
example (w : ℕ) : DecidableEq (Axis v n T w) := inferInstance
example (w : ℕ) : Encodable (Axis v n T w) := inferInstance

noncomputable section
variable {outer core : Band} (reg : RegularL v.b v.m v.q outer core)
    (ht : Restart.Prints T outer)

include ht in
theorem cells_print (i : BinaryAngles.Idx v n) :
    Restart.Prints (cells v n T i) (Single.plan v n reg i).B := by
  change (BinaryAngles.bottom (atPosition v i.1) outer).intervals = _
  unfold BinaryAngles.bottom cells
  split
  · simp only [Band.div]
    rw [ht,Finset.image_image,Finset.image_image]
    apply Finset.image_congr
    intro z _
    simp [Restart.liftPair]
    exact ⟨rfl,rfl⟩
  · simp only [Band.single,Finset.image_singleton]
    simp [Restart.liftPair,BinaryAngles.cutoff]
    rfl

def cellEquiv (i : BinaryAngles.Idx v n) :
    ↥(cells v n T i) ≃ (Single.plan v n reg i).Key :=
  Equiv.ofBijective
    (fun z => ⟨Restart.liftPair z.val, by
      rw [cells_print v n T reg ht i]
      exact Finset.mem_image_of_mem _ z.property⟩) (by
        constructor
        · intro a b eq
          have h := congrArg Subtype.val eq
          simp only [Restart.liftPair, Prod.mk.injEq, Rat.cast_inj] at h
          exact Subtype.ext (Prod.ext h.1 h.2)
        · rintro ⟨z,hz⟩
          change z ∈ (Single.plan v n reg i).B.intervals at hz
          rw [cells_print v n T reg ht i] at hz
          obtain ⟨a,ha,h⟩ := Finset.mem_image.mp hz
          exact ⟨⟨a,ha⟩,Subtype.ext h⟩)

lemma cellEquiv_val (i : BinaryAngles.Idx v n) (k : ↥(cells v n T i)) :
    (cellEquiv v n T reg ht i k).val = Restart.liftPair k.val := rfl

def rowEquiv (w : ℕ) : Axis v n T w ≃ Rows.Index (Single.plan v n reg) n w :=
  Equiv.sigmaCongrRight (by
    intro b
    cases b with
    | inl i => exact cellEquiv v n T reg ht i.1
    | inr _ => exact Equiv.refl Unit)

lemma rowEquiv_left (w : ℕ) (i : BinaryAngles.Idx v n)
    (d : Fin (atPosition v i.1).e) (k : ↥(cells v n T i)) :
    rowEquiv v n T reg ht w ⟨.inl ⟨i,d⟩,k⟩ =
      ⟨.inl ⟨i,d⟩,cellEquiv v n T reg ht i k⟩ := rfl

lemma rowEquiv_right (w : ℕ) (i : Fin n) (d : Fin w) (k : Unit) :
    rowEquiv v n T reg ht w ⟨.inr (i,d),k⟩ = ⟨.inr (i,d),k⟩ := rfl

lemma values_eq (w : ℕ) {L : Type} (x : BinaryAngles.Idx v n → L → ℤ) (y : Fin n → L → ℤ)
    (a : Axis v n T w) :
    values v n T w x y a =
      Rows.signal (Single.plan v n reg) n w x y (rowEquiv v n T reg ht w a).1 := rfl

lemma number_eq (w : ℕ) (a : Axis v n T w) :
    number v n T w a =
      Rows.number (Single.plan v n reg) n w (rowEquiv v n T reg ht w a).1 := rfl

end
end TicketAmounts
