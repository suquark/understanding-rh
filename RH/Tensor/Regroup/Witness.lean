module
public import RH.Tensor.Regroup.Panels
public import RH.Tensor.Regroup.Checking
import RH.Tactics.Diagonal

/-! The exceptional letter is a local account of the original graph.
It includes the certificate for failure of the disk test. The offset is
read from its centre, so that the letter has no further free choice. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel.Witness
open Function
variable {α D V : Type} (M : ℕ) (dir : α → Port) (t : α → Option (Fin 1)) (E : Env α → Prop)

abbrev W (M : ℕ) (α : Type) := Env (BadPanel.Label M α)
abbrev Letter (M : ℕ) (α : Type) := α ⊕ W M α

def centre (w : W M α) := w.self.1
def accept (w : W M α) := BadPanel.check M (dir (centre M w)) t E w
def project : Letter M α → α := Sum.elim id (centre M)

variable {M dir t E} {k : Port} {w : W M α}

theorem accept_at (hk : dir (centre M w) = k) :
    accept M dir t E w ↔ BadPanel.check M k t E w := by
  unfold accept
  rw [hk]

variable [Finite V] (M dir t E)

theorem lift_bad (G : Map V) (f : V → α) (k : Port) (hk : ∀ v, dir (f v) = k)
    (hc : G.Preconn) (hr : ∃! v, t (f v) = some 0)
    (hf : ∀ v, t (f v) ≠ none → G.flip (v,k) = (v,k))
    (bad : ¬ G.Disk []) (ok : ∀ v, E (G.env f v)) (hs : Nat.card V ≤ M) :
    ∃! y : V → W M α, (∀ v, centre M (y v) = f v) ∧
      (∀ v, accept M dir t E (y v)) ∧ G.Match (onPorts Env.sock y) := by
  obtain ⟨r,⟨he,hm⟩,hu⟩ := BadPanel.unique_lift M k t E G f hc hr hf bad ok hs
  refine ⟨fun v => (r v).val,⟨he,?_,hm⟩,?_⟩
  · intro v
    exact (accept_at (k := k) (by rw [show centre M (r v).val = f v from he v,hk])).mpr
      (r v).property
  · rintro y ⟨hy,ha,matchY⟩
    let r' : V → BadPanel.Rows M k t E :=
      fun v => ⟨y v,(accept_at (k := k) (by rw [hy,hk])).mp (ha v)⟩
    exact congrArg (fun x : V → BadPanel.Rows M k t E => fun v => (x v).val)
      (hu r' ⟨hy,matchY⟩)

/-- To check an exceptional part, the public grouping must still enforce
a common offset, reverse port balance, and at most one terminal. -/
theorem recover_bad (y : V → W M α) (k : Port) (hk : ∀ v, dir (centre M (y v)) = k)
    (ha : ∀ v, accept M dir t E (y v)) (hne : Nonempty V)
    (hb : Bal Env.sock (Multiset.tab y))
    (hr : ((Multiset.tab y).map (t ∘ centre M)).count (some 0) ≤ 1) :
    ∃! G : Map V, G.Match (onPorts Env.sock y) ∧ Injective (onPorts Env.sock y) ∧
      Nat.card V ≤ M ∧ G.Preconn ∧ (∃! v, t (centre M (y v)) = some 0) ∧
      (∀ v, t (centre M (y v)) ≠ none → G.flip (v,k) = (v,k)) ∧
      ¬ G.Disk [] ∧ ∀ v, E (G.env (centre M ∘ y) v) := by
  let r : V → BadPanel.Rows M k t E :=
    fun v => ⟨y v,(accept_at (hk v)).mp (ha v)⟩
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  have h := BadPanel.sound (r := r) hne hm (by rw [Multiset.map_tab] at hr ⊢; exact hr)
  exact ⟨G,⟨hm,h.sockets,h.size,h.conn,h.root,h.fixed,h.bad,h.local_ok⟩,
    fun _ h' => h'.1.unique hm h.sockets⟩

variable [Finite α] (wt : α → ℤ) (charge : α → D → ℤ) (cheap : ∀ a, |wt a| ≤ 1)

abbrev table : Kit 1 D :=
  Split.table M dir t E (accept M dir t E) (wt ∘ project M) (charge ∘ project M)
    (fun a => cheap (project M a))

local notation "U" => table M dir t E wt charge cheap

abbrev read : (U).R → α := project M ∘ eval

set_option exponentiation.threshold 5000 in
theorem records (s : Scale) (size : M ≤ s.mesoSize) (letters : Nat.card α ≤ 2^s.B 199) :
    Nat.card (U).R ≤ 2^s.B 200 := by
  refine (JoinPanel.card M _ _ _ _ _).trans ?_
  have hc : Nat.card (Map.RootCheck.Label M) ≤ (M+1+2)^45 * 2 := Map.RootCheck.card
  rw [Nat.card_sum,W,Env.card,BadPanel.Label,Nat.card_prod]
  diag_bound s [size,letters,hc]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel.Witness
end
end
