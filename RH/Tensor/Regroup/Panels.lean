module
public import RH.Tensor.Grammar.GrammarKnit
public import RH.Tensor.Planar.DiskPanel
public import RH.Tensor.Diagonal.MesoSpec
import RH.Tactics.Diagonal
public import RH.Tensor.Regroup.Rotation

/-! Certify the port graph of a proposed part with one marked terminal.
All local tests on the original letters are read on the reconstructed
neighbourhood. Panel certificates make the oriented socket names unique.
Each true panel has exactly one way of adding these certificates. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel

open Function
variable {α D V : Type} (M : ℕ) (t : α → Option (Fin 1)) (E : Env α → Prop)

abbrev Label (M : ℕ) (α : Type) := α × PanelChecker.Label M 1

def check (e : Env (Label M α)) : Prop :=
  E (e.map Prod.fst) ∧ PanelChecker.accepts (e.map fun a => (t a.1, a.2))

abbrev Rows := {e : Env (Label M α) // check M t E e}

variable {M t E}

def eval (r : Rows M t E) : α := r.val.self.1
def cert (r : Rows M t E) := r.val.self.2
def name (r : Rows M t E) := PanelChecker.name (cert r)
def terminal (r : Rows M t E) := t (eval r)
abbrev sock (r : Rows M t E) := r.val.sock

theorem realize {G : Map V} {r : V → Rows M t E}
    (hm : G.Match (onPorts sock r)) (v : V) :
    (r v).val = G.env (fun u => (r u).val.self) v :=
  (Map.match_env (e := fun u => (r u).val)).mp hm v

theorem check_at {G : Map V} {r : V → Rows M t E}
    (hm : G.Match (onPorts sock r)) (v : V) :
    E (G.env (eval ∘ r) v) ∧
      PanelChecker.accepts (G.env (fun u => (terminal (r u), cert (r u))) v) := by
  have p := (r v).property
  rw [realize hm v] at p
  exact p

variable [Finite V]

theorem sound {G : Map V} {r : V → Rows M t E}
    (hne : Nonempty V) (hm : G.Match (onPorts sock r))
    (hr : ((Multiset.tab r).map terminal).count (some 0) ≤ 1) :
    (Injective (onPorts sock r) ∧ G.Panel (terminal ∘ r)) ∧
    Injective (name ∘ r) ∧ Nat.card V ≤ M ∧ ∀ v, E (G.env (eval ∘ r) v) := by
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hp,hi,hs⟩ := HasPanelCert.rootStep G (terminal ∘ r) (cert ∘ r)
    (fun v => (check_at hm v).2) hne hr
  refine ⟨⟨?_,hp⟩,hi,hs,fun v => (check_at hm v).1⟩
  intro d e h
  have he := congrArg Prod.fst h
  exact Prod.ext
    (hi (congrArg (fun a : Dart (Label M α) => PanelChecker.name a.1.2) he))
    (congrArg (fun a : Dart (Label M α) => a.2) he)

variable (M t E)

theorem unique_lift (G : Map V) (f : V → α)
    (hp : G.Panel (t ∘ f)) (ok : ∀ v, E (G.env f v)) (hs : Nat.card V ≤ M) :
    ∃! r : V → Rows M t E, (∀ v, eval (r v) = f v) ∧ G.Match (onPorts sock r) := by
  obtain ⟨c,hc,_,uc⟩ := PanelChecker.complete G (t ∘ f) hs hp
  let l (v : V) : Label M α := (f v, c v)
  refine ⟨fun v => ⟨G.env l v,ok v,hc v⟩, ⟨fun _ => rfl,G.match_env_of l⟩, ?_⟩
  rintro r ⟨ha,hm⟩
  have eq : (fun v => cert (r v)) = c := uc _ (fun v => by
    change PanelChecker.accepts (G.env (fun u => (t (f u), cert (r u))) v)
    rw [← funext ha]
    exact (check_at hm v).2)
  have he : (fun v => (r v).val.self) = l :=
    funext fun v => Prod.ext (ha v) (congrFun eq v)
  exact funext fun v => Subtype.ext ((realize hm v).trans (by rw [he]))

variable [Finite α] (wt : α → ℤ) (charge : α → D → ℤ)
    (cheap : ∀ a, |wt a| ≤ 1)

def kit : Kit 1 D where
  R := Rows M t E
  K := Dart (Label M α)
  terminal := terminal
  bit _ := false
  sock := sock
  pos := Nat.one_pos
  sound hne _ _ hm hr := (sound hne hm hr).1
  charge r := charge (eval r)
  heat _ := 0
  wt r := wt (eval r)
  cheap r := cheap (eval r)

local notation "U" => kit M t E wt charge cheap

theorem valid_graph (G : Map V) (r : V → (U).R) (hne : Nonempty V)
    (hm : G.Match (onPorts (U).sock r))
    (hr : (U).roots (Multiset.tab r) ≤ 1) :
    (Injective (onPorts (U).sock r) ∧ G.Panel (t ∘ eval ∘ r)) ∧
    Injective (name ∘ r) ∧ Nat.card V ≤ M ∧ ∀ v, E (G.env (eval ∘ r) v) :=
  sound hne hm hr

theorem size (x) (c : (U).Cfg x) : c.rows.card ≤ M := by
  rcases c with ⟨m,h⟩
  obtain ⟨W,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := h.exists_match rfl
  change (Multiset.tab f).card ≤ _
  rw [Multiset.card_tab]
  exact (sound (h.nonempty rfl) hm h.roots.le).2.2.1

theorem card :
    let n := Nat.card α * (M+1+2)^45
    Nat.card (U).R ≤ n * (n*4)^4 := by
  intro n
  have a : Nat.card (Label M α) ≤ n := by
    rw [Label, Nat.card_prod]
    exact Nat.mul_le_mul_left _ PanelChecker.card
  have b : Nat.card (U).R ≤ Nat.card (Env (Label M α)) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Env.card] at b
  exact b.trans (Nat.mul_le_mul a (Nat.pow_le_pow_left (Nat.mul_le_mul_right 4 a) 4))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel
end
end

/-! On a fixed enumeration of the vertices, the multiset of certified
records determines the wiring. Costs, signs and displays come from the
original letters at the centres of the local environments. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel
open Function
variable {α D V : Type} [Finite α] [Finite V]
  (M : ℕ) (t : α → Option (Fin 1)) (E : Env α → Prop)
  (wt : α → ℤ) (charge : α → D → ℤ) (cheap : ∀ a, |wt a| ≤ 1)

local notation "U" => kit M t E wt charge cheap

theorem lift_cfg (G : Map V) (f : V → α)
    (hp : G.Panel (t ∘ f)) (ok : ∀ v, E (G.env f v)) (hs : Nat.card V ≤ M) :
    ∃! r : V → (U).R, (∀ v, eval (r v) = f v) ∧ G.Match (onPorts (U).sock r) ∧
      (U).Valid (fun _ => false) (Multiset.tab r) := by
  obtain ⟨r,⟨he,hm⟩,uniq⟩ := unique_lift M t E G f hp ok hs
  have panel : G.Panel ((U).terminal ∘ r) := by
    change G.Panel (t ∘ (eval ∘ r))
    rw [show eval ∘ r = f from funext he]
    exact hp
  exact ⟨r, ⟨he,hm,bal_tab.mpr ⟨G,hm⟩,Knit.roots_eq_of_panel panel,
    fun _ _ _ _ => rfl⟩, fun r' h => uniq r' ⟨h.1,h.2.1⟩⟩

/-- Empty rows are excluded explicitly, as in the soundness condition of Knit. -/
theorem recover (r : V → (U).R) (hne : Nonempty V)
    (hb : Bal (U).sock (Multiset.tab r))
    (hr : (U).roots (Multiset.tab r) ≤ 1) :
    ∃! G : Map V, G.Match (onPorts (U).sock r) ∧
      Injective (onPorts (U).sock r) ∧ G.Panel (t ∘ eval ∘ r) ∧
      Injective (name ∘ r) ∧ Nat.card V ≤ M ∧ ∀ v, E (G.env (eval ∘ r) v) := by
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  obtain ⟨⟨inj,panel⟩,rest⟩ := valid_graph M t E wt charge cheap G r hne hm hr
  exact ⟨G,⟨hm,inj,panel,rest⟩,fun _ h => h.1.unique hm inj⟩

theorem unique_graph (x) (c : (U).Cfg x) (r : V → (U).R) (eq : Multiset.tab r = c.rows) :
    ∃! G : Map V, G.Match (onPorts (U).sock r) ∧
      Injective (onPorts (U).sock r) ∧ G.Panel (t ∘ eval ∘ r) ∧
      Injective (name ∘ r) ∧ Nat.card V ≤ M ∧ ∀ v, E (G.env (eval ∘ r) v) :=
  recover M t E wt charge cheap r (c.valid.nonempty eq)
    (eq.symm ▸ c.valid.bal) (eq.symm ▸ c.valid.roots.le)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel
end
end

/-! Private panels use one fixed table for every cut. At an ordinary site,
the letter specifies which old port becomes zero. The direction is compared
across every edge, and the old local test is read in the old numbering.
A site handled separately gets a one-vertex panel with all four ports free. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel
open Function
variable {α V : Type}
  (bad : α → Bool) (dir : α → Port) (t : α → Option (Fin 1))
  (E : Env α → Prop) (B : α → Prop)

def marker (a : α) : Option (Fin 1) := if bad a then some 0 else t a

def switch (e : Env α) : Prop :=
  (∀ i, bad e.self = bad (e.nbr i).1) ∧
  if bad e.self then B e.self ∧ ∀ i, e.nbr i = (e.self,i)
  else (∀ i, dir e.self = dir (e.nbr i).1) ∧ E (e.turn (-(dir e.self)))

/-- This statement refers to the old port numbering on the induced graph. -/
structure Ordinary (G : Map V) (f : V → α) (k : Port) : Prop where
  good (v : V) : bad (f v) = false
  direction (v : V) : dir (f v) = k
  conn : G.Preconn
  root : ∃! v, t (f v) = some 0
  stub (v : V) : t (f v) ≠ none → G.flip (v,k) = (v,k)
  disk : G.Disk []
  test (v : V) : E (G.env f v)

/-- In this branch even two different ports on the sole vertex
cannot be joined. Here B is the separate local check on its letter. -/
structure Single (H : Map V) (f : V → α) : Prop where
  flagged (v : V) : bad (f v) = true
  point : Nonempty V
  only : Subsingleton V
  stubs (d : Dart V) : H.flip d = d
  test (v : V) : B (f v)

def Cases (H : Map V) (f : V → α) : Prop :=
  (∃ k, Ordinary bad dir t E (H.turn (-k)) f k) ∨ Single bad B H f

variable {bad dir t E B} {G H : Map V} {f : V → α} {k : Port} [Finite V]

theorem Ordinary.rotated (h : Ordinary bad dir t E G f k) (B : α → Prop) :
    (G.turn k).Panel (marker bad t ∘ f) ∧
      ∀ v, switch bad dir E B ((G.turn k).env f v) := by
  have eq : marker bad t ∘ f = t ∘ f := funext fun v => by simp [marker,h.good]
  rw [eq]
  refine ⟨(G.turn_panel_iff k _ h.conn h.root h.stub).mpr h.disk,?_⟩
  intro v
  unfold switch
  simp only [Map.env_self,Map.env_nbr,h.good,h.direction, Bool.false_eq_true,ite_false]
  rw [Map.turn_env,Env.turn_neg]
  exact ⟨fun _ => trivial,fun _ => trivial,h.test v⟩

theorem Single.panel (h : Single bad B H f) (dir : α → Port) (t : α → Option (Fin 1))
    (E : Env α → Prop) :
    H.Panel (marker bad t ∘ f) ∧ ∀ v, switch bad dir E B (H.env f v) := by
  have := h.only
  obtain ⟨a⟩ := h.point
  have hc : H.Preconn := fun x y => by rw [Subsingleton.elim x y]
  have hr : ∃! v, (marker bad t ∘ f) v = some 0 :=
    ⟨a,by simp [marker,h.flagged],fun v _ => Subsingleton.elim v _⟩
  refine ⟨(Map.closed_panel_iff _ hc hr (fun v _ => h.stubs (v,0))).mpr ?_,?_⟩
  · intro u hu
    have hz : ∀ d, u d = 0 := fun d => hu.zero d (by simp) (h.stubs d)
    simp [Map.totalArea, Map.vertexArea,hz]
  · intro v
    unfold switch
    simp [h.flagged,h.stubs,h.test]

theorem cases_iff :
    Cases bad dir t E B H f ↔
      H.Panel (marker bad t ∘ f) ∧ ∀ v, switch bad dir E B (H.env f v) := by
  constructor
  · rintro (⟨k,h⟩|h)
    · have e := (H.turn_neg (-k))
      rw [neg_neg] at e
      simpa only [e] using h.rotated B
    · exact h.panel dir t E
  rintro ⟨hp,h⟩
  let a := hp.root 0
  have hb (v : V) : bad (f v) = bad (f a) :=
    (hp.preconn v a).const (bad ∘ f) (fun d => (h d.1).1 d.2)
  cases e : bad (f a) with
  | false =>
    have good (v : V) := (hb v).trans e
    have localCheck (v : V) :
        (∀ i, dir (f v) = dir (f (H.flip (v,i)).1)) ∧
          E ((H.env f v).turn (-dir (f v))) := by
      simpa only [Map.env_self,Map.env_nbr,good,Bool.false_eq_true,ite_false] using (h v).2
    let k := dir (f a)
    have same (v : V) : dir (f v) = k :=
      (hp.preconn v a).const (dir ∘ f) (fun d => (localCheck d.1).1 d.2)
    have eq : marker bad t ∘ f = t ∘ f := funext fun v => by simp [marker,good]
    rw [eq] at hp
    have turn : (H.turn (-k)).turn k = H := by
      simpa only [neg_neg] using H.turn_neg (-k)
    refine Or.inl ⟨k,good,same,hp.preconn.turn _,hp.each 0,?_,?_,?_⟩
    · intro v hv
      rw [← Map.turn_stub,turn]
      exact hp.stub v hv
    · exact ((Map.closed_panel_iff _ hp.preconn (hp.each 0) hp.stub).mp hp).turn _
    · intro v
      rw [Map.turn_env,← same v]
      exact (localCheck v).2
  | true =>
    have flag (v : V) := (hb v).trans e
    have localCheck (v : V) : B (f v) ∧ ∀ i, (H.env f v).nbr i = (f v,i) := by
      simpa only [Map.env_self,flag,ite_true] using (h v).2
    have root (v : V) : (marker bad t ∘ f) v = some 0 := by simp [marker,flag]
    have only : Subsingleton V := ⟨fun x y => (hp.each 0).unique (root x) (root y)⟩
    refine Or.inr ⟨flag,⟨a⟩,only,?_,fun v => (localCheck v).1⟩
    rintro ⟨v,i⟩
    exact Prod.ext (only.elim _ _) (congrArg (fun d : Dart α => d.2) ((localCheck v).2 i))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel
end
end

/-! The left summand contains ordinary sites. A right letter stores
all information for an individual exceptional site, including any local
witness demanded by B. No default ordinary letter is needed. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel.Split
open Function
variable {α β D V : Type}
  (dir : α → Port) (t : α → Option (Fin 1)) (E : Env α → Prop) (B : β → Prop)

def bad : α ⊕ β → Bool := Sum.elim (fun _ => false) (fun _ => true)
def direction : α ⊕ β → Port := Sum.elim dir (fun _ => 0)
def root : α ⊕ β → Option (Fin 1) := Sum.elim t (fun _ => none)
def extra : α ⊕ β → Prop := Sum.elim (fun _ => False) B
def base (e : Env (α ⊕ β)) : Prop := ∃ u : Env α, e = u.map Sum.inl ∧ E u

theorem base_iff (e : Env α) : base (β := β) E (e.map Sum.inl) ↔ E e := by
  refine ⟨?_,fun h => ⟨e,rfl,h⟩⟩
  rintro ⟨u,hu,h⟩
  have eq : e = u := by
    apply Env.ext
    · exact Sum.inl.inj (congrArg Env.self hu)
    · funext i
      have hi := congrArg (fun z => z.nbr i) hu
      exact Prod.ext (Sum.inl.inj (congrArg Prod.fst hi)) (congrArg (fun d : Dart (α ⊕ β) => d.2) hi)
  exact eq.symm ▸ h

abbrev terminal : α ⊕ β → Option (Fin 1) := marker bad (root t)
abbrev localRule : Env (α ⊕ β) → Prop := switch bad (direction dir) (base E) (extra B)

structure Piece (G : Map V) (f : V → α) (k : Port) : Prop where
  direction (v : V) : dir (f v) = k
  conn : G.Preconn
  root : ∃! v, t (f v) = some 0
  stub (v : V) : t (f v) ≠ none → G.flip (v,k) = (v,k)
  disk : G.Disk []
  test (v : V) : E (G.env f v)

def Decoded (H : Map V) (z : V → α ⊕ β) : Prop :=
  (∃ k f, z = Sum.inl ∘ f ∧ Piece dir t E (H.turn (-k)) f k) ∨
  (∃ b : β, z = (fun _ => Sum.inr b) ∧ B b ∧ Nonempty V ∧
    Subsingleton V ∧ ∀ d, H.flip d = d)

variable {dir t E B} {H G : Map V} {z : V → α ⊕ β} {f : V → α} {k : Port}

theorem decoded_iff [Finite V] :
    Decoded dir t E B H z ↔
      H.Panel (terminal t ∘ z) ∧ ∀ v, localRule dir E B (H.env z v) := by
  rw [← cases_iff]
  constructor
  · rintro (⟨k,f,rfl,h⟩|⟨b,rfl,hb,a,s,st⟩)
    · refine Or.inl ⟨k,fun _ => rfl,h.direction,h.conn,h.root,h.stub,h.disk,?_⟩
      exact fun v => (base_iff E _).mpr (h.test v)
    · exact Or.inr ⟨fun _ => rfl,a,s,st,fun _ => hb⟩
  · rintro (⟨k,h⟩|h)
    · have left (v : V) : ∃ a : α, z v = Sum.inl a := by
        have := h.good v
        cases hv : z v with
        | inl a => exact ⟨a,rfl⟩
        | inr b => rw [hv] at this; contradiction
      choose f hf using left
      obtain rfl : z = Sum.inl ∘ f := funext hf
      refine Or.inl ⟨k,f,rfl,h.direction,h.conn,h.root,h.stub,h.disk,?_⟩
      exact fun v => (base_iff (β := β) E ((H.turn (-k)).env f v)).mp (h.test v)
    · obtain ⟨v⟩ := h.point
      have hv := h.flagged v
      have ht := h.test v
      cases hz : z v with
      | inl a => rw [hz] at hv; contradiction
      | inr b =>
        rw [hz] at ht
        exact Or.inr ⟨b,funext fun w => (congrArg z (h.only.elim w v)).trans hz,ht,
          h.point,h.only,h.stubs⟩

theorem Piece.decoded (h : Piece dir t E G f k) (B : β → Prop) :
    Decoded dir t E B (G.turn k) (Sum.inl ∘ f) :=
  Or.inl ⟨k,f,rfl,by rw [Map.turn_neg]; exact h⟩

/-- Each side of the split is tested on the appropriate alphabet. -/
abbrev table [Finite α] [Finite β] (M : ℕ) (dir : α → Port) (t : α → Option (Fin 1))
    (E : Env α → Prop) (B : β → Prop) (wt : α ⊕ β → ℤ)
    (charge : α ⊕ β → D → ℤ) (cheap : ∀ a, |wt a| ≤ 1) :=
  kit M (terminal t) (localRule dir E B) wt charge cheap

variable [Finite α] [Finite β] [Finite V] (M : ℕ) (dir t E B)
  (wt : α ⊕ β → ℤ) (charge : α ⊕ β → D → ℤ) (cheap : ∀ a, |wt a| ≤ 1)

local notation "U" => table M dir t E B wt charge cheap

theorem encode (H : Map V) (z : V → α ⊕ β) (h : Decoded dir t E B H z)
    (hs : Nat.card V ≤ M) :
    ∃! r : V → (U).R, (∀ v, eval (r v) = z v) ∧ H.Match (onPorts (U).sock r) ∧
      (U).Valid (fun _ => false) (Multiset.tab r) :=
  lift_cfg M _ _ wt charge cheap H z (decoded_iff.mp h).1 (decoded_iff.mp h).2 hs

theorem decode (x) (c : (U).Cfg x) (r : V → (U).R) (eq : Multiset.tab r = c.rows) :
    ∃! H : Map V, H.Match (onPorts (U).sock r) ∧
      Injective (onPorts (U).sock r) ∧ Injective (name ∘ r) ∧ Nat.card V ≤ M ∧
      Decoded dir t E B H (eval ∘ r) := by
  obtain ⟨H,⟨hm,hi,hp,hn,hs,he⟩,_⟩ := unique_graph M _ _ wt charge cheap x c r eq
  exact ⟨H,⟨hm,hi,hn,hs,decoded_iff.mpr ⟨hp,he⟩⟩,fun _ h => h.1.unique hm hi⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel.Split
end
end
