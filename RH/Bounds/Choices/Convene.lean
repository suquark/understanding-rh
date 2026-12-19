module
public import RH.Digits.Residues.Survey.ResidueWinner
import Mathlib.Data.List.Nodup
public import RH.Bounds.Stage.StageReach

/-! Compare every order at a prime with the same pool of lifts.
Each prime occurs once. Both sides use the same degree and prefix. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Named
namespace ExactPrice.CommonRow
open RationalOnly Issue Temperatures

abbrev Lot := (p : Nat.Primes) × Residue.Together p.val
abbrev Demand := {d : List Lot // (d.map Sigma.fst).Nodup}

instance prime_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def stages {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
    (primary : ℕ → ℕ → Residue.Sweep q) (aux : ℕ → ℕ → Residue.Sweep p)
    (r k : ℕ) : Demand :=
  if h : q = p then
    ⟨[⟨⟨p,hp.out⟩,⟨[h ▸ primary k r, aux k r],[]⟩⟩], List.nodup_singleton _⟩
  else
    ⟨[⟨⟨q,hq.out⟩,⟨[primary k r],[]⟩⟩,⟨⟨p,hp.out⟩,⟨[aux k r],[]⟩⟩],
      List.nodup_cons.mpr ⟨fun mem => h (congrArg Subtype.val (List.mem_singleton.mp mem)),
        List.nodup_singleton _⟩⟩

namespace Demand

def trial (d : Demand) (B N : ℕ) :=
  d.val.all fun a => a.snd.check B N

theorem sufficient {d : Demand} (h : ∀ a ∈ d.val, ∀ s ∈ a.snd.jobs, s.Ready) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop, d.trial B N = true := by
  have all : ∀ᶠ B : ℕ in atTop, ∀ a ∈ d.val, ∀ s ∈ a.snd.jobs, ∀ pool, ∀ᶠ N in atTop,
      s.acceptsWith B pool N = true :=
    (eventually_all_finite d.val.finite_toSet).mpr fun a ha =>
      (eventually_all_finite a.snd.jobs.finite_toSet).mpr (h a ha)
  filter_upwards [all] with B hb
  simp only [trial,Residue.Together.check,List.all_eq_true]
  exact (eventually_all_finite d.val.finite_toSet).mpr fun a ha =>
    (eventually_all_finite a.snd.jobs.finite_toSet).mpr fun s hs => hb a ha s hs (a.snd.pool B)

def tally (d : Demand) (B : ℕ) (x : Reading → Amount) :=
  d.val.all fun a => a.snd.jobs.all fun s => (winner a.snd B x s).isSome

theorem tally_ok {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)
    {d : Demand} {B N : ℕ} {l : List Amount}
    (h : d.trial B N = true) (e : Certificate.check (prefixAt N) l = true) :
    d.tally B (Residue.Claim.entry (prefixAt N) l) = true := by
  simp only [trial,List.all_eq_true] at h
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨a,ha,_⟩ := wins w p.snd (h p hp) (Certificate.confirmed w e)
    (Residue.Claim.read_entry w _ _) s hs
  exact Option.isSome_iff_exists.mpr ⟨a,ha⟩

end Demand
end ExactPrice.CommonRow
end
