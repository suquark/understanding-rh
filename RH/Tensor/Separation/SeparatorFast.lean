module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Separation.SeparatorConstruction
public import RH.Tensor.Separation.SeparatorGraded
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open Graded

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

abbrev port := Codec.fin 4

structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)

theorem ports {b : Budget} : Nat.card Port ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)

theorem trials {b : Budget} : Nat.card Trial ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)

theorem stats {b : Budget} : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]; exact le_trans (by decide) (b.big _)

theorem four {b : Budget} : 4 ≤ 2 ^ b.fuel 0 :=
  le_trans (le_trans (by decide) (b.big _)) Nat.lt_two_pow_self.le

/-- Codec for sum labels. -/
abbrev label (M : ℕ) := (Codec.fin M).prod port

abbrev sumRow (M : ℕ) : Codec (Block.Row M 4 Round.Stat) :=
  let total := Codec.fin (M*4+1)
  (label M).prod (Codec.pi fun _ : Round.Stat => total)

abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))

abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (sumRow M)

abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))

abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  Codec.pi fun _ : Fin t => round M

abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)

variable [Numeric]

theorem recognize {b : Budget} (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (time : t ≤ b.fuel 0) :
    Recognize b 8 (alphabet M t) := by
  have name := Numeric.fin b M (by omega)
  have v := Numeric.fin b (M+1) (by omega)
  have d := Numeric.fin b (4*M+1) room
  have tot := Numeric.fin b (M*4+1) (by omega)
  have rows := (name.prod (Numeric.fin b 4 four)).prod (tot.array stats)
  have head := name.prod (v.prod (d.prod (name.array trials)))

  have one := head.prod rows
  have small' : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (one.array small').mono (by decide)

theorem pairs {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+2) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  rw [show (fun s => x 0 s + x 1 s + x 2 s + x 3 s) = (fun s => (x 0 s + x 1 s) + (x 2 s + x 3 s)) by funext s; rw [add_assoc]]
  exact (((h 0).add (h 1)).add ((h 2).add (h 3))).mono (by omega)

/-! ## Tree checks -/

theorem port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨(Numeric.fin S.b 4 four).fast.len_le, .const _⟩

theorem parentTest {e : σ → Env (Parent.Label M)} (h : Info S 14 (label M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true)) :
    Query S 23 (fun s => Parent.Test (e s) (r s)) := by
  have depth := h.self.fst.val
  have up (i) := (h.nbr i).fst.val.add (.tiny 1)
  have p := h.self.snd
  have all := Query.all ports (fun i => depth.le (up i))
  have atRoot := hr.imp ((depth.eq (.tiny 0)).and (p.eq_const 0))
  have chosen := Query.all ports (fun i => (p.eq_const i).imp (depth.eq (up i)))
  have chosen' : Query S 18 (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    refine chosen.congr ?_
    intro s
    exact ⟨fun hc => hc _ rfl, fun hc i hi => hi ▸ hc⟩
  have tie := Query.all ports (fun i =>
    (depth.eq (up i)).imp (p.val.le (port_const i).val))
  have notRoot : Query S 15 (fun s => r s = false) := hr.not.congr (by simp)
  exact (all.and (atRoot.and (notRoot.imp (chosen'.and tie)))).mono (by decide)

theorem sumTest {e : σ → Env (Block.Row M 4 Round.Stat)} (h : Info S 14 (sumRow M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true))
    {w : σ → Round.Stat → ℕ} (hw : ∀ k, Amount S 23 (fun u => w u k)) :
    Query S 27 (fun s => Block.Check (e s) (r s) (w s)) := by
  have labelInfo : Info S 14 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩
  have read (k) (i) : Amount S 18 (fun s => Block.read (e s) k i) := by
    have p := (h.nbr i).fst
    have sends := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite sends ((h.nbr i).snd.get k).val (.tiny 0)
  have eq := Query.all stats (fun k => (h.self.snd.get k).val.eq ((hw k).add (pairs (read k))))
  exact ((parentTest labelInfo hr).and eq).mono (by decide)

theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 12 ((Codec.fin M).prod c) e) :
    Info S 14 c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S 14 (c.prod port)
      (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide), fun i => (next i).fst, fun i => (next i).snd⟩

/-! ## Header stats and checks -/

theorem load {a} (h : Access S 12 (header M) a) (room : 32*Q ≤ 2 ^ S.b.fuel 0) :
    Amount S 14 (fun s => Round.loadOf Q (a s)) :=
  ((h.snd.snd.fst.val.scale (by omega : Q ≤ 2 ^ S.b.fuel 0))).add h.snd.fst.val

omit [Numeric] in
theorem listed_before {j a} (ha : Access S 12 (header M) a)
    (hj : Access S 12 (Codec.fin M) j) (k : Trial) :
    Query S 15 (fun u => ∃ l, l < k ∧ Round.targetsOf (a u) l = j u) :=
  Query.ex trials fun l =>
    (Query.const (l < k)).and ((ha.snd.snd.snd.get l).eq hj)

theorem counts {i j a b} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a) (hj : Access S 12 (Codec.fin M) j)
    (hb : Access S 12 (header M) b)
    (room : 32*Q ≤ 2 ^ S.b.fuel 0) (s : Round.DartStat) :
    Query S 19 (fun u => Round.counts Q (i u) (a u) (j u) (b u) s) := by
  have target := ha.snd.snd.snd
  rcases s with _| s
  · exact (Query.const True).mono (by decide)
  have la := load ha room
  have lb := load hb room
  have earlier := (la.lt lb).or ((lb.eq la).and (hj.val.lt hi.val))
  have sel : Query S 18 (fun u => Round.selected (i u) (a u) (j u) s) := by
    rcases s with _| k
    · exact (Query.all trials fun k => (listed_before ha hj k).or
        (((target.get k).eq hi).not.and ((target.get k).val.le hj.val))).not
    · exact (hj.eq (target.get k)).mono (by decide)
  exact sel.and (earlier.and (hb.fst.eq hj))

theorem weight {e} (h : Info S 12 ((Codec.fin M).prod (header M)) e)
    (room : 32*Q ≤ 2 ^ S.b.fuel 0) (s : Round.Stat) :
    Amount S 23 (fun u => Round.weight Q (e u) s) := by
  classical
  cases s with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some s =>
    have i := h.self.fst
    have j (t) := (h.nbr t).fst
    have chosen (t) := (i.eq (j t)).not.and
      (counts i h.self.snd (j t) (h.nbr t).snd room s)
    exact pairs (fun t => Amount.ite (chosen t) (.tiny 1) (.tiny 0))

theorem check {i a} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ s, Amount S 12 (fun u => z u s))
    (room : 32*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 24 (fun u => Round.Check Q (i u) (a u) (z u)) := by
  have vol := ha.snd.fst.val
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have labels := Query.all trials fun k => ((target.get k).eq hi).or
    (((Amount.tiny 0).lt (hz (some (Round.mass k)))).and (listed_before ha (target.get k) k).not)
  have good := labels.and ((hz (some (some none))).eq (.tiny 0))
  have ok (k) := (load ha room).lt ((hz (some (Round.mass k))).scale room)
  have center := (Query.all trials (fun k => (ok k).not)).and (x.eq hi)
  have first := Query.ex trials (fun k => (ok k).and ((x.eq (target.get k)).and
    (Query.all trials (fun l => (ok l).imp (Query.const (k ≤ l))))))
  exact (vol.eq (hz none)).and ((deg.eq (hz (some none))).and (good.and (center.or first)))

theorem roundTest {e} (h : Info S 11 (roundInput M) e)
    (room : 32*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 30 (fun u => Round.Test Q (e u)) := by
  have heads : Info S 12 ((Codec.fin M).prod (header M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.1)) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun t => (h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst,
      fun t => (h.side t).mono (by decide)⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows : Info S 12 ((Codec.fin M).prod (sumRow M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.2)) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.snd,
      fun t => (h.nbr t).snd.fst.prod (h.nbr t).snd.snd.snd,
      fun t => (h.side t).mono (by decide)⟩
  have agree := Query.all ports (fun t =>
    ((heads.nbr t).fst.eq i).imp (a.eq (heads.nbr t).snd))

  have root : Query S 14 (fun u => decide ((e u).self.1 = (e u).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have sums := sumTest (mask rows) root (weight heads room)
  have eqs := check i a
    (z := fun u s => ((e u).self.2.2.2.2 s).val)
    (fun s => (rows.self.snd.snd.get s).val) room
  exact (agree.and (sums.and ((h.self.fst.eq h.self.snd.fst).imp eqs))).mono (by decide)

/-! ## Iteration -/

theorem test {e} (h : Info S 9 (input M t) e)
    (room : 32*Q ≤ 2 ^ S.b.fuel 0) (time : t ≤ S.b.fuel 0) :
    Query S 32 (fun u => Separator.Test Q (e u)) := by
  have prev {x : σ → Fin M × Label M t} (a : Access S 9 (input M t) x)
      (i : Fin (t+1)) : Access S 9 (Codec.fin M) (fun u => before i (x u)) := by
    cases i using Fin.cases with
    | zero => exact a.fst
    | succ k => exact (a.snd.get k).fst.fst
  have rd (i : Fin t) : Info S 11 (roundInput M)
      (fun u => (e u).map fun r => (r.1, before i.castSucc r, r.2 i)) :=
    ⟨h.self.fst.prod ((prev h.self i.castSucc).prod (h.self.snd.get i)),
      fun j => (h.nbr j).fst.prod
        ((prev (h.nbr j) i.castSucc).prod ((h.nbr j).snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have steps := Query.all (by simpa using time : Nat.card (Fin t) ≤ S.b.fuel 0)
    (fun i => roundTest (rd i) room)
  exact steps.mono (by decide)

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
