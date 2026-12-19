module
public import RH.Digits.Recovery.Signals.IntegerTable
public import RH.Digits.Recovery.Signals.LabelBook
public import RH.Digits.Recovery.Circuits.Circuit

/-! Ordered pairs of bins and the integer interval of accepted outputs. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open Resonance

def bins (n : ℕ) : DigitLabels.Labels (Fan.Bin n) where
  all := .back :: .low :: ((List.finRange n).map Fan.Bin.mid ++ [.high])
  eq := inferInstance
  cover x := by cases x <;> simp

def pairs (n : ℕ) := (bins n).pair (bins n)

def admit {n : ℕ} (b : ℕ) : Fan.Bin n × Fan.Bin n → Bool
  | (.mid i, .mid j) => decide (i.val+1+b^50 ≤ b^380 ∧ b^380+b^50 ≤ j.val)
  | _ => false

def keep {n : ℕ} (b d : ℕ) (i j : Fan.Bin n) : Finset (Fan.Bin n) :=
  match i,j with
  | .mid u, .mid v =>
    if admit b (i,j) then (slice n (outputs b d u v)).image Fan.Bin.mid else ∅
  | _,_ => ∅

variable {q b d : ℕ} {p : Params q}

theorem admit_iff (e : (b:ℝ) = p.B) (i j : p.Bin) :
    admit b (i,j) = true ↔ i.AcceptX ∧ j.AcceptY := by
  change Fan.Bin p.count at i j
  cases i <;> cases j <;>
    simp [admit,Params.Bin.AcceptX,Params.Bin.AcceptY,Params.Bin.reg]
  rename_i i j
  simpa [Params.Bin.AcceptX,Params.Bin.AcceptY,Params.Bin.reg] using
    and_congr (left_integer e i) (right_integer e j)

theorem keep_eq (e : (b:ℝ) = p.B) (hd : 2 ≤ d) (hd' : d ≤ p.k) (i j : p.Bin) :
    keep b d i j = retained d i j := by
  ext k
  refine Iff.trans ?_ (Iff.trans (triples_spec e hd hd' (i,j,k)) mem_retained.symm)
  change Fan.Bin p.count at i j k
  cases i with
  | mid x =>
    cases j with
    | mid y =>
      cases k with
      | mid z =>
        simp [keep,admit,triplets,slice_spec _ x,slice_spec _ y,y.isLt]
        split <;> simp_all <;> omega
      | _ => simp [keep,triplets]; split <;> simp
    | _ => simp [keep,triplets]
  | _ => simp [keep,triplets]

def packets {n : ℕ} {A : Type} [AddCommMonoid A] (b d : ℕ)
    (z : Fan.Bin n × Fan.Bin n → Fan.Bin n → A) : A :=
  ∑ i ∈ (bins n).all.toFinset, ∑ j ∈ (bins n).all.toFinset, ∑ l ∈ keep b d i j, z (i,j) l

theorem packets_eq {A : Type} [AddCommMonoid A] (e : (b:ℝ) = p.B) (hd : 2 ≤ d)
    (hd' : d ≤ p.k) (z : p.Bin × p.Bin → p.Bin → A) :
    packets b d z = ∑ i, ∑ j, ∑ l ∈ retained d i j, z (i,j) l := by
  have all : (bins p.count).all.toFinset = (Finset.univ : Finset p.Bin) := by
    ext i
    exact iff_of_true (List.mem_toFinset.mpr ((bins _).cover i)) (Finset.mem_univ _)
  unfold packets
  rw [all]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr (keep_eq e hd hd' i j) (fun _ _ => rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
end
