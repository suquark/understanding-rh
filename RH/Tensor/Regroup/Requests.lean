module
public import RH.Tensor.Regroup.Dictionary
public import RH.Tensor.Grammar.GrammarSocket

/-! At a displayed site, post its own claim and each of its three neighbors
immediately. Claims from a remote history carry no neighbors. Even repeated
displays have a unique sorted dictionary: only the grants are deduplicated. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
open scoped Classical

abbrev Idx (B : ℕ) := Fin 3 → Pos B
abbrev Pair (K P : Type) (B : ℕ) := Claim K P B × Idx B
abbrev Req (K P : Type) (B : ℕ) := Claim K P B ⊕ Pair K P B

variable {K P : Type} {B H : ℕ} (near : P → Fin 3 → P)

def basic : Req K P B → Claim K P B := Sum.elim id Prod.fst
def active : Req K P B → Option (Pair K P B) := Sum.elim (fun _ => none) some
def requests (m : Multiset (Req K P B)) := m.filterMap active
def reqKey (x : Req K P B) := (basic x).1
def rowKey (g : Grant K P B) := g.1.1

def neighbor (v : Pair K P B) (j : Fin 3) : Claim K P B :=
  (v.1.1,v.1.2.1,v.2 j,near v.1.2.2.2 j)

def raised (m : Multiset (Req K P B)) :=
  m.map basic + (requests m).bind fun v => Multiset.tab (neighbor near v)

def scope (m : Multiset (Req K P B)) := sites (raised near m)

variable {m : Multiset (Req K P B)} {z : Multiset (Grant K P B)} {a : K} {p : P}

theorem request_basic {v} (h : v ∈ requests m) : v.1 ∈ m.map basic := by
  obtain ⟨u,hu,eq⟩ := (Multiset.mem_filterMap ..).mp h
  refine Multiset.mem_map.mpr ⟨u,hu,?_⟩
  rcases u with c|t
  · cases eq
  · exact congrArg Prod.fst (Option.some.inj eq)

theorem mem_scope : p ∈ scope near m a ↔
    (∃ k i, (a,k,i,p) ∈ m.map basic) ∨
    ∃ v ∈ requests m, v.1.1 = a ∧ ∃ j, near v.1.2.2.2 j = p := by
  rw [scope,mem_sites,raised]
  constructor
  · rintro ⟨k,i,hm⟩
    rcases Multiset.mem_add.mp hm with hb|hb
    · exact Or.inl ⟨_,_,hb⟩
    obtain ⟨v,hv,hu⟩ := Multiset.mem_bind.mp hb
    obtain ⟨j,he⟩ := Multiset.mem_tab.mp hu
    exact Or.inr ⟨v,hv,congrArg Prod.fst he,j,
      congrArg (fun c : Claim K P B => c.2.2.2) he⟩
  · rintro (⟨k,i,h⟩|⟨v,hv,rfl,j,rfl⟩)
    · exact ⟨k,i,Multiset.mem_add.mpr (.inl h)⟩
    · exact ⟨_,_,Multiset.mem_add.mpr (.inr (Multiset.mem_bind.mpr
        ⟨v,hv,Multiset.mem_tab.mpr ⟨j,rfl⟩⟩))⟩

theorem raised_card (m : Multiset (Req K P B)) :
    (raised near m).card = m.card + (requests m).card * 3 := by
  rw [raised,Multiset.card_add,Multiset.card_map]
  congr 1
  generalize requests m = u
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    rw [Multiset.cons_bind,Multiset.card_add,Multiset.card_tab,Nat.card_fin,ih,
      Multiset.card_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem raised_le (m : Multiset (Req K P B)) : (raised near m).card ≤ m.card * 4 := by
  rw [raised_card]
  have h : (requests m).card ≤ m.card := by
    unfold requests
    induction m using Multiset.induction_on with
    | empty => simp
    | cons t v ih =>
      rw [Multiset.filterMap_cons,Multiset.card_cons]
      cases active t <;> simp <;> omega
  omega

variable [LinearOrder P]

structure Honest (m : Multiset (Req K P B)) : Prop where
  names : ∀ c ∈ m.map basic, Named (scope near m) c
  tables : ∀ v ∈ requests m, ∀ j, v.2 j =
    number B (scope near m v.1.1) (near v.1.2.2.2 j)

theorem honest_iff : Honest near m ↔ Valid (raised near m) := by
  constructor
  · intro h
    apply valid_of_named
    intro x hx
    rcases Multiset.mem_add.mp hx with hb|hb
    · exact h.names x hb
    obtain ⟨v,hv,hu⟩ := Multiset.mem_bind.mp hb
    obtain ⟨j,rfl⟩ := Multiset.mem_tab.mp hu
    exact ⟨(h.names _ (request_basic hv)).1,h.tables v hv j⟩
  · intro h
    refine ⟨fun _ hx => h.named (Multiset.mem_add.mpr (.inl hx)),fun v hv j => ?_⟩
    have hit : neighbor near v j ∈ raised near m :=
      Multiset.mem_add.mpr (.inr (Multiset.mem_bind.mpr ⟨v,hv,Multiset.mem_tab.mpr ⟨j,rfl⟩⟩))
    exact (h.named hit).2

abbrev Paid (H : ℕ) (m : Multiset (Req K P B)) (z : Multiset (Grant K P B)) :=
  Checked H (raised near m) z

theorem paid_iff (cap : m.card * 4 ≤ H) : Honest near m ↔ ∃! z, Paid near H m z := by
  rw [honest_iff]
  constructor
  · intro h
    obtain ⟨r,hr⟩ := h.issue ((raised_le near m).trans cap)
    exact ⟨r,hr,fun _ ht => Checked.unique ht hr⟩
  · rintro ⟨r,h,_⟩
    exact h.valid

theorem row_keys (h : Paid near H m z) : a ∈ z.map rowKey ↔ a ∈ m.map reqKey := by
  have row : z.map rowKey = (z.map Prod.fst).map Prod.fst := by rw [Multiset.map_map]; rfl
  have base : m.map reqKey = (m.map basic).map Prod.fst := by rw [Multiset.map_map]; rfl
  rw [row,base,h.granted,Multiset.mem_map,Multiset.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rcases Multiset.mem_add.mp (Multiset.mem_dedup.mp hu) with hb|hb
    · exact ⟨u,hb,rfl⟩
    obtain ⟨v,hv,hu⟩ := Multiset.mem_bind.mp hb
    obtain ⟨j,rfl⟩ := Multiset.mem_tab.mp hu
    exact ⟨_,request_basic hv,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,Multiset.mem_dedup.mpr (Multiset.mem_add.mpr (.inl hu)),rfl⟩

/-- Only the forward neighbor needs a membership proof: on a true edge
the reverse entry follows from the actual cable direction. -/
theorem checks_iff (rev : Fin 3 → Fin 3) (back : ∀ p j, near (near p j) (rev j) = p)
    {S : Finset P} (size : S.card ≤ B) {q : P} (hq : q ∈ S) {j : Fin 3}
    (hpj : near p j ∈ S) :
    (number B S (near p j) = number B S q ∧ number B S (near q (rev j)) = number B S p)
      ↔ q = near p j := by
  constructor
  · exact fun h => (number_mono size).injOn hq hpj h.1.symm
  · rintro rfl
    exact ⟨rfl,congrArg (number B S) (back p j)⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
