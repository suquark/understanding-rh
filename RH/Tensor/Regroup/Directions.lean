module
public import RH.Tensor.Regroup.Witness
import all RH.Tensor.Planar.DiskPanel
import all RH.Tensor.Regroup.Rotation

/-! A consistency check at neighbouring letters need not assume that
the graph is connected. Parent depths force a path to the root before
the port offsets are known to agree. -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
namespace Map.RootCheck
open PanelChecker Separator
variable {M : ℕ} {V : Type} {G : Map V} {t : V → Option (Fin 1)}
  {c : V → Label M} {d : V → Port}

private def depth (c : Label M) := Parent.depth (show Packed M 1 from c.1).1.1

private theorem lower
    (hc : ∀ v, test ((G.env (fun u => (t u,c u)) v).turn (d v)))
    (v : V) (hv : t v ≠ some 0) :
    ∃ i, depth (c (G.flip (v,i)).1) < depth (c v) := by
  have h := ((hc v).1.names).1
  have p := (h.2.2 (by exact decide_eq_false hv)).1
  let i := (show Packed M 1 from (c v).1).1.1.2
  refine ⟨i+d v, ?_⟩
  exact Nat.lt_of_succ_le (show depth (c (G.flip (v,i+d v)).1) + 1 ≤ depth (c v) from p.symm.le)

public theorem reaches
    (hc : ∀ v, test ((G.env (fun u => (t u,c u)) v).turn (d v))) (v : V) :
    ∃ r, t r = some 0 ∧ G.Reach v r := by
  induction v using (measure (fun z => depth (c z))).wf.induction with
  | h v ih =>
    by_cases hv : t v = some 0
    · exact ⟨v,hv,.refl _⟩
    obtain ⟨i,hi⟩ := lower hc v hv
    obtain ⟨r,hr,he⟩ := ih _ hi
    exact ⟨r,hr,(G.reach_flip (v,i)).trans he⟩

public theorem conn_of_offsets
    (hc : ∀ v, test ((G.env (fun u => (t u,c u)) v).turn (d v)))
    (hr : Subsingleton {v // t v = some 0}) : G.Preconn := by
  intro v w
  obtain ⟨x,hx,px⟩ := reaches hc v
  obtain ⟨y,hy,py⟩ := reaches hc w
  have h : x = y := congrArg Subtype.val (hr.1 ⟨x,hx⟩ ⟨y,hy⟩)
  subst y
  exact px.trans py.symm

end Map.RootCheck

namespace Grammar.Mark.BadPanel
variable {α V : Type} [Finite V] {M : ℕ} {dir : α → Port}
  {t : α → Option (Fin 1)} {E : Env α → Prop}
  {y : V → Env (Label M α)}

/-- Adjacent letters agree on the offset by their local check E.
All rows therefore have the same offset, as a consequence of balance
and root multiplicity. The empty case is excluded to make k unique. -/
public theorem uniform_offset
    (loc : ∀ e, E e → ∀ i, dir e.self = dir (e.nbr i).1)
    (ha : ∀ v, check M (dir (y v).self.1) t E (y v)) (hne : Nonempty V)
    (hb : Bal Env.sock (Multiset.tab y))
    (hr : ((Multiset.tab y).map (fun e => t e.self.1)).count (some 0) ≤ 1) :
    ∃! k : Port, ∀ v, dir (y v).self.1 = k := by
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  have he := (Map.match_env (e := y)).mp hm
  let d := fun v => dir (y v).self.1
  let t' := fun v => t (y v).self.1
  let c := fun v => (y v).self.2
  have h (v : V) : check M (d v) t E (G.env (fun u => (y u).self) v) := by
    rw [← he v]
    exact ha v
  have hc (v) : Map.RootCheck.test ((G.env (fun u => (t' u, c u)) v).turn (d v)) :=
    (h v).2.2.2
  rw [Multiset.map_tab,Multiset.count_tab,Finite.card_le_one_iff_subsingleton] at hr
  have conn := Map.RootCheck.conn_of_offsets hc hr
  obtain ⟨x⟩ := hne
  refine ⟨d x,fun v => (conn v x).const d ?_,fun k hk => (hk x).symm⟩
  exact fun z => loc _ (h z.1).1 z.2

end Grammar.Mark.BadPanel

namespace Grammar.Mark.JoinPanel.Witness
variable {α V : Type} [Finite V] (M : ℕ) (dir : α → Port)
  (t : α → Option (Fin 1)) (E : Env α → Prop)

public theorem common_offset (y : V → W M α)
    (ha : ∀ v, accept M dir t E (y v))
    (hb : Bal Env.sock (Multiset.tab y))
    (hr : ((Multiset.tab y).map (t ∘ centre M)).count (some 0) ≤ 1)
    (loc : ∀ e, E e → ∀ i, dir e.self = dir (e.nbr i).1) :
    ∃ k, ∀ v, dir (centre M (y v)) = k := by
  by_cases hne : Nonempty V
  · exact (BadPanel.uniform_offset (y := y) (t := t) loc ha hne hb hr).exists
  · exact ⟨0,fun x => False.elim (hne ⟨x⟩)⟩

end Grammar.Mark.JoinPanel.Witness
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
