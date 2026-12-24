module
public import RH.Tensor.Simulation.RingCodec

/-! The two ends of a cable read opposite copies of the same pair of stars. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
open Codec
variable {s : Scale}

def pair (a b : Host.Star s) (j : Fin s.n) : Bool :=
  if hj : j.val < (starCodec s).len then
    (starCodec s).val a ((starCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (starCodec s).len then
    (starCodec s).val b ((starCodec s).pos.symm ⟨_, hj⟩)
  else false

theorem pair_rev (a b : Host.Star s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega

def index (k : (starCodec s).idx) : Fin s.n :=
  ⟨((starCodec s).pos k).val, by have := length_ok s; omega⟩

theorem pair_index (a b : Host.Star s) (k) :
    pair a b (index k) = (starCodec s).val a k := by
  simp only [pair, index, dite_eq_left (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]

theorem pair_rev_index (a b : Host.Star s) (k) :
    pair a b (index k).rev = (starCodec s).val b k := by
  rw [← pair_rev, pair_index]

def pack (u : Host.Star s × (Dir → Host.Star s)) : Cables s :=
  fun d => pair u.1 (u.2 d)

def encode (a : View s) : Invoc s := (a.1, pack a.2)

theorem easy_encode (s : Scale) (w : ℕ) :
    (invocCodec s).Easy w (viewCodec s).src 0 encode := by
  have ha := Easy.id (viewCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : View s => pair a.2.1 (a.2.2 d) j)
  unfold pair
  split_ifs
  · exact ha.snd.fst _
  · exact ha.snd.snd.apply d _
  · exact .const _

theorem easy_decode (s : Scale) (w : ℕ) :
    (viewCodec s).Easy w ((invocCodec s).ofFn encode) 0 id := by
  have ha := Easy.from_input (invocCodec s) encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_prod_iff.mpr ⟨?_, easy_pi_iff.mpr ?_⟩⟩
  · intro k
    exact (ha.snd.apply 0 (index k)).congr fun _ => pair_index ..
  · intro d k
    exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..

/-- Only the all-zero wiring contributes in the unit branch. -/
def blank (s : Scale) : Cables s := fun _ _ => false

theorem blank_rev (s : Scale) (d d' : Dir) (j : Fin s.n) :
    blank s d j = blank s d' j.rev := rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
