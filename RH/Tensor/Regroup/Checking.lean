module
public import RH.Tensor.Regroup.RootCheck
public import RH.Tensor.Grammar.GrammarSocket

/-! Public rows in a nondisk part. Each row states the entire labelled
neighbourhood in the original port numbering. Reversal compares both
ends of a port. Only the disk classifier uses the uniform rotation. -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function

@[expose] public section
namespace Grammar.Mark.BadPanel

variable {α V : Type} (M : ℕ) (k : Port) (t : α → Option (Fin 1)) (E : Env α → Prop)

abbrev Label (M : ℕ) (α : Type) := α × Map.RootCheck.Label M

def check (e : Env (Label M α)) : Prop :=
  E (e.map Prod.fst) ∧
  (t e.self.1 ≠ none → e.nbr k = (e.self,k)) ∧
  e.self.2.2 = true ∧
  Map.RootCheck.test ((e.map (fun a => (t a.1, a.2))).turn k)

abbrev Rows := {e : Env (Label M α) // check M k t E e}

variable {M k t E}

def eval (r : Rows M k t E) : α := r.val.self.1
def cert (r : Rows M k t E) := r.val.self.2
def name (r : Rows M k t E) := PanelChecker.name (cert r).1
def terminal (r : Rows M k t E) := t (eval r)
abbrev sock (r : Rows M k t E) := r.val.sock

variable {G : Map V} {r : V → Rows M k t E}

theorem realize (hm : G.Match (onPorts sock r)) (v : V) :
    (r v).val = G.env (fun u => (r u).val.self) v :=
  (Map.match_env (e := fun u => (r u).val)).mp hm v

theorem check_at (hm : G.Match (onPorts sock r)) (v : V) :
    E (G.env (eval ∘ r) v) ∧
    (terminal (r v) ≠ none →
      onDart (fun u => (r u).val.self) (G.flip (v,k)) = ((r v).val.self,k)) ∧
    (cert (r v)).2 = true ∧
    Map.RootCheck.test ((G.env (fun u => (terminal (r u),cert (r u))) v).turn k) := by
  have p := (r v).property
  rw [realize hm v] at p
  exact p

theorem valid (hm : G.Match (onPorts sock r)) :
    Map.RootCheck.Valid (G.turn k) (terminal ∘ r) (cert ∘ r) :=
  (Map.RootCheck.turned_iff _).mpr fun v => (check_at hm v).2.2.2

variable [Finite V]

structure Facts (G : Map V) (r : V → Rows M k t E) : Prop where
  matched : G.Match (onPorts sock r)
  sockets : Injective (onPorts sock r)
  names : Injective (name ∘ r)
  size : Nat.card V ≤ M
  conn : G.Preconn
  root : ∃! v, terminal (r v) = some 0
  fixed : ∀ v, terminal (r v) ≠ none → G.flip (v,k) = (v,k)
  bad : ¬ G.Disk []
  local_ok : ∀ v, E (G.env (eval ∘ r) v)

theorem sound (hne : Nonempty V) (hm : G.Match (onPorts sock r))
    (hr : ((Multiset.tab r).map terminal).count (some 0) ≤ 1) : Facts G r := by
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hc,hu,hi,hs⟩ := Map.RootCheck.rootStep (valid hm) hne hr
  have conn := (G.turn_preconn_iff k).mp hc
  have inj : Injective (onDart fun u => (r u).val.self) := by
    intro d z eq
    exact Prod.ext (hi (congrArg (fun x : Dart (Label M α) => PanelChecker.name x.1.2.1) eq))
      (congrArg (fun a : Dart (Label M α) => a.2) eq)
  have fixed (v : V) (hv : terminal (r v) ≠ none) : G.flip (v,k) = (v,k) :=
    inj ((check_at hm v).2.1 hv)
  refine ⟨hm,fun _ _ eq => inj (congrArg Prod.fst eq),hi,hs,conn,hu,fixed,?_,
    fun v => (check_at hm v).1⟩
  obtain ⟨v⟩ := hne
  exact (Map.RootCheck.rotated_bad k ((Map.RootCheck.turned_iff _).mp (valid hm))
    conn hu fixed v).mp (check_at hm v).2.2.1

variable (M k t E)

theorem unique_lift (G : Map V) (f : V → α) (hc : G.Preconn)
    (hr : ∃! v, t (f v) = some 0) (hf : ∀ v, t (f v) ≠ none → G.flip (v,k) = (v,k))
    (bad : ¬ G.Disk []) (ok : ∀ v, E (G.env f v)) (hs : Nat.card V ≤ M) :
    ∃! r : V → Rows M k t E, (∀ v, eval (r v) = f v) ∧ G.Match (onPorts sock r) := by
  obtain ⟨c,hc',uc⟩ := Map.RootCheck.unique M (G.turn k) (t ∘ f) (hc.turn k) hr hs
  let l (v : V) : Label M α := (f v, c v)
  have act := (Map.RootCheck.turned_iff k).mp hc'
  have local_check (v : V) : check M k t E (G.env l v) := by
    refine ⟨ok v,?_,(Map.RootCheck.rotated_bad k act hc hr hf v).mpr bad,act v⟩
    intro hv
    change onDart l (G.flip (v,k)) = _
    rw [hf v hv]
    rfl
  refine ⟨fun v => ⟨G.env l v,local_check v⟩, ⟨fun _ => rfl,G.match_env_of l⟩, ?_⟩
  rintro r ⟨ha,hm⟩
  have eq : (fun v => cert (r v)) = c := uc _ (by
    rw [← funext ha]
    exact valid hm)
  have he : (fun v => (r v).val.self) = l :=
    funext fun v => Prod.ext (ha v) (congrFun eq v)
  exact funext fun v => Subtype.ext ((realize hm v).trans (by rw [he]))

end Grammar.Mark.BadPanel
end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
