module
public import RH.Digits.Rows.DigitOrder
public import RH.Digits.Recovery.Signals.IntegerBins
import all RH.Digits.Recovery.Lower.Extract

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open Resonance
@[expose] public section

def slice (n : ℕ) (ends : ℕ × ℕ) : Finset (Fin n) :=
  (Finset.Ico ends.1 (min ends.2 n)).attachFin fun _ h =>
    ((Finset.mem_Ico.mp h).2.trans_le (min_le_right ..))

theorem slice_spec {n : ℕ} (u : ℕ × ℕ) (j : Fin n) :
    j ∈ slice n u ↔ u.1 ≤ j.val ∧ j.val < u.2 := by
  rw [slice,Finset.mem_attachFin,Finset.mem_Ico,lt_min_iff,and_iff_left j.isLt]

/-- The half-open interval of output indices. Division on integers is floor division. -/
def outputs (b d i j : ℕ) : ℕ × ℕ :=
  let a := (b:ℤ)^12 * d
  let c := (b:ℤ)^12 * ((d:ℤ)*j-((j:ℤ)-i))
  let r := (d:ℤ)*((b:ℤ)^12+((j:ℤ)-i))
  ((-((r-c)/a)).toNat, ((r+c)/a+1).toNat)

variable {n b d q : ℕ} {p : Params q}
theorem outputs_spec (hb : 0 < b) (hd : 0 < d) (i j k : Fin n) :
    k ∈ slice n (outputs b d i j) ↔ inside b d i j k := by
  have ha : 0 < (b:ℤ)^12*d := by positivity
  rw [slice_spec, outputs, inside]
  dsimp only
  rw [Int.toNat_le,neg_le,Int.lt_toNat,Int.lt_add_one_iff,
    Int.le_ediv_iff_mul_le ha, Int.le_ediv_iff_mul_le ha]
  have hv (z : ℤ) : (b:ℤ)^12 * |z| = |(b:ℤ)^12*z| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (b:ℤ)^12)]
  rw [hv,abs_le]
  constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith only [a,c]

def leftBins (b n : ℕ) : Finset (Fan.Bin n) :=
  (slice n (0,b^380-b^50)).image Fan.Bin.mid

def triplets (b d n : ℕ) : Finset (Fan.Bin n × Fan.Bin n × Fan.Bin n) :=
  (slice n (0,b^380-b^50)).biUnion fun i =>
    (slice n (b^380+b^50,n)).biUnion fun j =>
      (slice n (outputs b d i j)).image
        (fun k => (Fan.Bin.mid i, Fan.Bin.mid j, Fan.Bin.mid k))

theorem left_bins (e : (b:ℝ) = p.B) (i : Fan.Bin p.count) :
    i ∈ leftBins b p.count ↔ Params.Bin.AcceptX (p:=p) i := by
  cases i with
  | mid x =>
    rw [← left_integer e x]
    simp [leftBins,slice_spec]
    omega
  | _ => simp [leftBins,Params.Bin.AcceptX,Params.Bin.reg]

theorem triples_spec (e : (b:ℝ) = p.B) (hd : 2 ≤ d) (hd' : d ≤ p.k)
    (u : Fan.Bin p.count × Fan.Bin p.count × Fan.Bin p.count) :
    u ∈ triplets b d p.count ↔ Params.Bin.Retain (p:=p) u.1 u.2.1 u.2.2 d := by
  rcases u with ⟨x,y,z⟩
  cases x with
  | mid i =>
    cases y with
    | mid j =>
      cases z with
      | mid k =>
        erw [integer_gate e hd hd' i j k]
        have hb : 0 < b := by exact_mod_cast (show 0 < (b:ℝ) from e.symm ▸ p.B_pos)
        have hout := outputs_spec hb (by omega : 0<d) i j k
        simp [triplets, hout, slice_spec _ i, slice_spec _ j, j.isLt]
        omega
      | _ => simp [triplets,Params.Bin.Retain,Params.Bin.reg]
    | _ => simp [triplets,Params.Bin.Retain,Params.Bin.AcceptY,Params.Bin.reg]
  | _ => simp [triplets,Params.Bin.Retain,Params.Bin.AcceptX,Params.Bin.reg]

end
open Resonance.Extract

variable {q : ℕ} {p : Params q} {b : ℕ}

private theorem reindex_eq {A : ℕ → Type} (f : (n:ℕ) → A n) {l r : ℕ} (h : l = r) :
    cast (congrArg A h) (f l) = f r := by cases h; rfl

/-- The active mid-bin indices are the consecutive integers strictly
below b^380 - b^50. The left endpoint is included. -/
def mids (e : (b:ℝ) = p.B) :
    Fin (b^380-b^50) ≃ {i : p.Bin // i.AcceptX} where
  toFun j := ⟨.mid ⟨j.val,by have := integer_count e; omega⟩,
    (left_integer e _).mp (by dsimp;omega)⟩
  invFun y := by
    rcases y with ⟨i,hi⟩
    change Fan.Bin p.count at i
    cases i with
    | mid j => exact ⟨j.val,by have := (left_integer e j).mpr hi; omega⟩
    | _ => exact False.elim hi.1
  left_inv j := rfl
  right_inv y := by
    rcases y with ⟨i,hi⟩
    change Fan.Bin p.count at i
    cases i with
    | mid j => rfl
    | _ => exact False.elim hi.1

def indices (e : (b:ℝ) = p.B) : DigitOrder (Keys p) :=
  DigitOrder.bit.pair ⟨_,mids e⟩

@[instance_reducible] def keyOrder (e : (b:ℝ) = p.B) : Fintype (Keys p) :=
  letI : Fintype {i : p.Bin // i.AcceptX} := Fintype.subtype
    (cast (congrArg (fun n => Finset (Fan.Bin n)) (integer_count e)) (leftBins b (2*b^380)))
    (by erw [reindex_eq (leftBins b) (integer_count e)]; exact left_bins e)
  inferInstance

@[instance_reducible] def packetOrder (e : (b:ℝ) = p.B) : Fintype (Bool × Triples p) :=
  letI : Fintype (Triples p) := Fintype.subtype
    (cast (congrArg (fun n => Finset (Fan.Bin n × Fan.Bin n × Fan.Bin n)) (integer_count e))
      (triplets b p.k (2*b^380)))
    (by erw [reindex_eq (triplets b p.k) (integer_count e)]; exact triples_spec e p.k_ge le_rfl)
  inferInstance

end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
