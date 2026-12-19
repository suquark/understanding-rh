module
public import RH.Digits.Recovery.Signals.CircuitGates
public import RH.Digits.Recovery.Signals.LabelBook
public import RH.Digits.Recovery.Circuits.Square

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

def DigitOrder.names {X : Type} (o : DigitOrder X) : DigitLabels.Labels X :=
  (DigitLabels.Labels.fin o.n).change o.enum

namespace DigitLabels.Labels

def active {X : Type} (d : Labels X) (f : X → Bool) : Labels {x // f x} where
  all := (d.all.filter f).attach.map (fun u => ⟨u.val,(List.mem_filter.mp u.property).2⟩)
  cover x := by
    refine List.mem_map.mpr ⟨⟨x.val,List.mem_filter.mpr ⟨d.cover x.val,x.property⟩⟩,?_,rfl⟩
    exact List.mem_attach ..
  eq := letI := d.eq; inferInstance

end DigitLabels.Labels
namespace ExactSites
open Resonance

def paidTriple {n : ℕ} (b d : ℕ) (t : Fan.Bin n × Fan.Bin n × Fan.Bin n) : Bool :=
  decide (t.2.2 ∈ keep b d t.1 t.2.1)

def deck (b d n : ℕ) : DigitLabels.Labels {t : Fan.Bin n × Fan.Bin n × Fan.Bin n //
    paidTriple b d t = true} :=
  ((bins n).pair (pairs n)).active fun t => paidTriple b d t

def packetsAt (b d : ℕ) := DigitOrder.bit.names.pair (deck b d (2*b^380))

theorem matchPackets {q b : ℕ} {p : Params q} (e : (b:ℝ) = p.B) :
    {t : Fan.Bin (2*b^380) × Fan.Bin (2*b^380) × Fan.Bin (2*b^380) //
      paidTriple b p.k t = true} =
    {t : p.Bin × p.Bin × p.Bin // t.1.Retain t.2.1 t.2.2 p.k} := by
  rw [integer_count e]
  refine congrArg (@Subtype (Fan.Bin p.count × Fan.Bin p.count × Fan.Bin p.count)) ?_
  funext t
  refine propext (Iff.trans (decide_eq_true_iff) ?_)
  erw [keep_eq e p.k_ge le_rfl]
  exact mem_retained

def packetDeck {q b : ℕ} {p : Params q} (e : (b:ℝ) = p.B) :
    DigitLabels.Labels (Bool × {t : p.Bin × p.Bin × p.Bin // t.1.Retain t.2.1 t.2.2 p.k}) :=
  cast (congrArg (fun T => DigitLabels.Labels (Bool × T)) (matchPackets e)) (packetsAt b p.k)

end ExactSites
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
