module
public import RH.Tensor.Regroup.Public
public import RH.Tensor.Regroup.Costs
import RH.Tactics.Diagonal
public import RH.Tensor.Simulation.RingWeave

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params
open scoped Classical
set_option exponentiation.threshold 5000

namespace Register
variable {s : Scale} {m q : ℕ}

/-- Exact regrouping at the switch suffices. All the later sparse charges
and the fast description are supplied by the two independent compilers. -/
def join (U : Kit (RingHost.arity s) (axes Unit q)) (R : Register s)
    (h : R.Valid) (fmt : R.Format) (hq : q ≤ s.T)
    (V : Kit 1 (axes Unit q)) (g : V.R → Multiset R.Y)
    (one : ∀ r, (g r).card ≤ 1) (size : ∀ x (c : V.Cfg x), c.rows.card ≤ s.mesoSize)
    (cold : ∀ r, V.heat r = 0)
    (card : Nat.card V.R ≤ 2^s.B 200)
    (charge : ∀ r d, |V.charge r d| ≤ (2:ℤ)^s.B 200)
    (cap : ∀ x (e : R.Proposal) (u : R.Keys e → V.Cfg (fun _ => false)),
      R.accept x e (fun i => (u i).rows.bind g) →
      (frontGate m s q).Accept (R.data.exponent e.val) (bill u) →
      (∑ i, (u i).rows.card) ≤ capacity m last s q)
    (regroup : ∀ x, woven m s q U x = R.value V g (frontGate m s q) x) :
    Join s m q U where
  Y := R.Y
  E := R.Proposal
  I := R.Keys
  j e := R.data.exponent e.val
  P := R.accept
  A := V
  tag := g
  marked := one
  labels := h.labels
  size := size
  cold := cold
  records := card
  weight := charge
  exterior := h.exterior
  count := h.count
  displays x e z hz := (funext hz.2).symm ▸ h.displays e
  cap := cap
  regroup := regroup
  compile W k small ok records weight bound := by
    have dim : Nat.card (FinalD s q) ≤ s.B 2 := by
      rw [final_dim hq]
      diag_bound s
    exact ⟨R.output _ W k, R.listed h fmt _ W k small ok dim records weight,
      R.output_eq h _ W k small bound⟩

end Register
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params
open scoped Classical

variable {s : Scale} {B : RingHost.Bus s} {A : Register s} {V : Kit 1 B.D}

/-- The two ends of the change of grouping. Each private record at the
switch still represents one original vertex. The station number is read
using only its group's public dictionary. -/
structure Projection (B : RingHost.Bus s) (A : Register s) (V : Kit 1 B.D) where
  pin : A.Proposal → s.Pin
  site : ∀ e, A.Keys e → V.R → RingHost.Site s
  tile : V.R → B.kit.R
  wt : ∀ r, B.kit.wt (tile r) = V.wt r
  fee : ∀ r, B.kit.charge (tile r) = V.charge r
  shift : ∀ e, A.data.exponent e.val = RingHost.shift s (pin e)

namespace Projection
variable (d : Projection B A V) (x : s.Input)

def row (e : A.Proposal) (k : A.Keys e) (r : V.R) : B.Record :=
  ((d.site e k r,RingHost.input x (d.site e k r),d.pin e),d.tile r)

def rows (e : A.Proposal) (u : A.Run V e) : Multiset B.Record :=
  ∑ k, (u k).rows.map (d.row x e k)

theorem pin_eq {e : A.Proposal} {u : A.Run V e} {t : B.Deal x}
    (eq : d.rows x e u = B.records t) : d.pin e = t.1.1 := by
  have h := B.inputs t
  have hn : B.records t ≠ 0 := by
    intro z
    have h1 := congrArg Multiset.card h
    rw [z, Multiset.filter_zero, Multiset.map_zero, Multiset.card_zero, Multiset.card_tab] at h1
    let _ : Nonempty (RingHost.Site s) := ⟨RingHost.origin s⟩
    exact (Nat.card_pos (α := RingHost.Site s)).ne h1
  obtain ⟨r,h⟩ := Multiset.exists_mem_of_ne_zero hn
  have h' := eq.symm ▸ h
  simp only [RingHost.Bus.records,Multiset.mem_sum,Multiset.mem_map] at h
  simp only [rows,Multiset.mem_sum,Multiset.mem_map] at h'
  obtain ⟨p,_,r1,_,hr⟩ := h
  obtain ⟨k,_,r2,_,hk⟩ := h'
  exact congrArg (fun t : B.Record => t.1.2.2) (hk.trans hr.symm)

theorem same {e : A.Proposal} {u : A.Run V e} {t : B.Deal x}
    (eq : d.rows x e u = B.records t) :
    A.data.exponent e.val = RingHost.shift s t.1.1 ∧
    bill u = B.cost t ∧
    (∑ k, (u k).rows.card) = ∑ i, (t.2 i).rows.card ∧
    (∏ k, V.weight (u k).rows) = ∏ i, B.kit.weight (t.2 i).rows := by
  refine ⟨(d.shift e).trans (congrArg (RingHost.shift s) (d.pin_eq x eq)),?_,?_,?_⟩
  · have ms {I : Type} [Fintype I] (z : I → Multiset B.Record) :
        (∑ i, z i).map (fun r => B.kit.charge r.2) =
          ∑ i, (z i).map (fun r => B.kit.charge r.2) :=
      map_sum (Multiset.mapAddMonoidHom (fun r : B.Record => B.kit.charge r.2)) _ _
    rw [← B.sum_cost,← eq, rows,ms,Multiset.sum_sum]
    exact Finset.sum_congr rfl fun k _ => by simp [row,Multiset.map_map, Function.comp_def,d.fee,Knit.cost]
  · simpa [rows,RingHost.Bus.records,Multiset.card_sum] using congrArg Multiset.card eq
  · have h := congrArg (fun s : Multiset B.Record => (s.map (fun r : B.Record => B.kit.wt r.2)).prod) eq
    simp only [rows, RingHost.Bus.records] at h
    have ms {I : Type} [Fintype I] (z : I → Multiset B.Record) :
        (∑ i, z i).map (fun r : B.Record => B.kit.wt r.2) = ∑ i, (z i).map (fun r : B.Record => B.kit.wt r.2) :=
      map_sum (Multiset.mapAddMonoidHom (fun r : B.Record => B.kit.wt r.2)) _ _
    simpa only [ms,Multiset.prod_sum,Multiset.map_map,row,Function.comp_def,
      d.wt,Kit.weight] using h

variable (g : V.R → Multiset A.Y)

abbrev Choices := Σ e, A.Accepted B.gate V g x e

def Matching (z : Choices (B := B) x g) (t : B.Deal x) :=
  d.rows x z.1 z.2.val = B.records t

theorem accepted {z : Choices (B := B) x g} {t} (h : d.Matching x g z t) :
    B.Accepted t := by
  obtain ⟨pin,bill,_,_⟩ := d.same x h
  unfold RingHost.Bus.Accepted
  rw [←pin,←bill]
  exact z.2.property.2

theorem tally
    (real : ∀ z, ∃ t, d.Matching x g z t)
    (unique : ∀ t, B.Accepted t → ∃! z, d.Matching x g z t) :
    (∑ c : RingHost.Call s, bundleValue (fun _ => B.kit) B.gate (RingHost.query s x c) (RingHost.shift s c.1)) =
      A.value V g B.gate x := by
  choose f hit using real
  let a (z : Choices (B := B) x g) : {t : B.Deal x // B.Accepted t} :=
    ⟨f z,d.accepted x g (hit z)⟩
  have ab : Function.Bijective a := by
    constructor
    · intro z y h
      have e : f z = f y := congrArg Subtype.val h
      exact (unique (f z) (a z).2).unique (hit z) (e.symm ▸ hit y)
    · rintro ⟨t,ht⟩
      obtain ⟨z,hz,_⟩ := unique _ ht
      exact ⟨z,Subtype.ext (B.records_inj x ((hit z).symm.trans hz))⟩
  let term (t : B.Deal x) := (2:ℝ)^B.exponent t *
    ((∏ i, B.kit.weight (t.2 i).rows : ℤ) : ℝ)
  let y (z : Choices (B := B) x g) :=
    (A.output B.gate V g).term (A.pack V z.1 z.2.val)
  have term_eq (z) : y z = term (a z).val := by
    obtain ⟨pin,cost,_,wt⟩ := d.same x (hit z)
    unfold y term
    rw [Register.term_pack,pin,cost,wt]
    rfl
  have left : (∑ c : RingHost.Call s, bundleValue (fun _ => B.kit) B.gate
      (RingHost.query s x c) (RingHost.shift s c.1)) = ∑ t : {t : B.Deal x // B.Accepted t}, term t.val := by
    have sub : (∑ t : {t : B.Deal x // B.Accepted t}, term t.val) =
        ∑ t : B.Deal x, if B.Accepted t then term t else 0 := by
      rw [← Finset.sum_filter,Finset.sum_subtype (p:=B.Accepted) _ (by simp)]
    rw [sub,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => by
      unfold bundleValue
      apply Finset.sum_congr
      · ext; simp
      · intros; rfl
  rw [left,← Fintype.sum_bijective a ab y (fun t => term t.val) term_eq,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun e _ => A.accepted_sum B.gate V g x e

end Projection
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params
open scoped Classical
set_option exponentiation.threshold 5000

namespace Projection
variable {s : Scale} {B : RingHost.Bus s} {A : Register s} {V : Kit 1 B.D}

/-- The local geometric test has a one-sided soundness proof. It gives an
old map with the requested inputs, even before the cost gate is used. -/
def Sound (d : Projection B A V) (g : V.R → Multiset A.Y) : Prop :=
  ∀ (x : s.Input) (z : Choices (B:=B) x g), ∃ S : RingHost.Bus.Snapshot B x,
    Multiset.tab S.f = d.rows x z.1 z.2.val

theorem Sound.real {d : Projection B A V} {g : V.R → Multiset A.Y} (h : d.Sound g)
    (x : s.Input) (z : Choices (B:=B) x g) : ∃ t, d.Matching x g z t := by
  obtain ⟨S,eq⟩ := h x z
  exact ⟨S.deal,eq.symm.trans S.deal_records.symm⟩

variable {m q : ℕ}

/-- It remains to recognise the old map and to show that each old deal
has a unique public and private extension. The row budget and the full
post-compression interface then follow from the original cost gate. -/
def tally_join (U : Kit (RingHost.arity s) (axes Unit q)) (R : Register s)
    (h : R.Valid) (fmt : R.Format) (hq : q ≤ s.T)
    (W : Kit 1 (axes Unit q)) (g : W.R → Multiset R.Y)
    (one : ∀ r, (g r).card ≤ 1) (size : ∀ x (c : W.Cfg x), c.rows.card ≤ s.mesoSize)
    (cold : ∀ r, W.heat r = 0)
    (card : Nat.card W.R ≤ 2^s.B 200)
    (charge : ∀ r d, |W.charge r d| ≤ (2:ℤ)^s.B 200)
    (cap : ∀ x (u : (bus m s q U).Deal x), (bus m s q U).Accepted u →
        ∑ i, (u.2 i).rows.card ≤ capacity m last s q)
    (d : Projection (bus m s q U) R W) (sound : d.Sound g)
    (unique : ∀ x (t : (bus m s q U).Deal x), (bus m s q U).Accepted t →
      ∃! z, d.Matching x g z t) : Join s m q U := by
  refine R.join U h fmt hq W g one size cold card charge ?_
    (fun x => d.tally x g (sound.real x) (unique x))
  intro x e u hp hg
  let z : Choices (B:=bus m s q U) x g := ⟨e,u,hp,hg⟩
  obtain ⟨t,eq⟩ := sound.real x z
  exact (d.same x eq).2.2.1.le.trans (cap x t (d.accepted x g eq))

end Projection
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end
