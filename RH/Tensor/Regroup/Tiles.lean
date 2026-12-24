module
public import RH.Tensor.Regroup.Values
public import RH.Tensor.Regroup.PanelLift
public import RH.Tensor.Regroup.Names
public import RH.Tensor.Regroup.StationCodes
import RH.Tactics.Diagonal

/-! A private record contains an old tile, the separator test with its
names ranked, the three neighbouring ranks, and the least cut dart
in the part. The separation packet already contains the rank of the
tile's own station. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator Separator.RankSep
open scoped Classical
set_option exponentiation.threshold 5000

variable {s : Scale} (B : RingHost.Bus s)
abbrev cap (s : Scale) := s.B (10^951)
abbrev pad (s : Scale) := 2^s.B 115
abbrev localSize (s : Scale) := (cap s+1)*pad s
abbrev size (s : Scale) := (s.N*s.L+(cap s+1))*pad s
abbrev count (s : Scale) := 128*roundsBits s.mesoShrink
abbrev rate (s : Scale) := 2*s.mesoShrink
abbrev Rank (s : Scale) := Fin (cap s+1)
abbrev Code (B : RingHost.Bus s) := B.kit.R ↪ Fin (pad s)
abbrev Stencil (s : Scale) := Packet (localSize s) (count s) (rate s)
abbrev Alphabet (B : RingHost.Bus s) :=
  B.kit.R × Stencil s × PublicLabels.Sized.shortEntry s × Dart (Fin (localSize s))

variable {B}
namespace Alphabet
variable (a : Alphabet B)
def tile := a.1
def note := a.2.1
def file := a.2.2.1
def anchor := a.2.2.2
def dir := a.anchor.2
def current := a.note.1
def name := a.current.1
def key := RankSep.last a.current
def rank : Rank s := (finProdFinEquiv.symm a.name).1

def crosses (i : Port) := ∃ h, a.note.2 i = .inr h
def visible : Prop :=
  B.marked a.tile ∨ (∃ j, B.kit.terminal a.tile = some (RingHost.early s j)) ∨ ∃ i, a.crosses i

def root : Option (Fin 1) := if a.name = a.anchor.1 then some 0 else none

def First (i : Port) : Prop :=
  a.anchor.1 < a.name ∨ a.anchor.1 = a.name ∧ a.anchor.2 ≤ i

/-- Within a part, both ends use the same dictionary. On a same-station
edge the file is copied. On a cable both ends point to one another by rank. -/
def Linked (i : Port) (b : Alphabet B) (j : Port) : Prop :=
  (B.Internal (a.tile,i) (b.tile,j) ∧ b.rank = a.rank ∧ b.file = a.file) ∨
    ∃ l, B.Bridge (a.tile,i) (b.tile,j) l ∧
      a.file l = b.rank ∧ b.file (RingHost.rev l) = a.rank

def Near (i : Port) (b : Alphabet B) (j : Port) : Prop :=
  a.anchor = b.anchor ∧ a.key = b.key ∧
    match a.note.2 i with
    | .inl y => y = (b.current,j) ∧ a.Linked i b j
    | .inr _ => (b,j) = (a,i) ∧ a.First i

def Test (c : Code B) (v : Env (Alphabet B)) : Prop :=
  let a := v.self
  a.name = finProdFinEquiv (a.rank,c a.tile) ∧ accepts a.note ∧
    (a.name = a.anchor.1 → a.crosses a.dir) ∧
    ∀ i, a.Near i (v.nbr i).1 (v.nbr i).2

theorem same_dir {c : Code B} {v} (h : Test c v) (i : Port) :
    v.self.dir = (v.nbr i).1.dir := congrArg Prod.snd (h.2.2.2 i).1

theorem root_visible {c : Code B} {v} (h : Test c v) (r : v.self.root ≠ none) :
    v.self.visible := by
  have e : v.self.name = v.self.anchor.1 := by
    by_contra m
    exact r (ite_eq_right m)
  exact .inr (.inr ⟨_, h.2.2.1 e⟩)

theorem card (c : Code B) : Nat.card (Alphabet B) ≤ 2^s.B 155 := by
  have rows : Nat.card B.kit.R ≤ 2^s.B 115 := by
    simpa [pad] using Nat.card_le_card_of_injective c c.injective
  have letters := padded_card s
  have light := PublicLabels.Sized.entry_small s
  have n := padded_names s
  rw [Nat.card_prod,Nat.card_prod,@Nat.card_prod (PublicLabels.Sized.shortEntry s) _,
    @Nat.card_prod (Fin (localSize s)) Port,Nat.card_fin,Nat.card_fin]
  exact (Nat.mul_le_mul rows (Nat.mul_le_mul letters
    (Nat.mul_le_mul light (Nat.mul_le_mul_right 4 n)))).trans (by diag_bound s)

end Alphabet

def code (small : Nat.card B.kit.R ≤ 2^s.B 114) : Code B :=
  (Finite.equivFin B.kit.R).toEmbedding.trans (Fin.castLEEmb
    (small.trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide : 114 ≤ 115)))))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open JoinPanel
open scoped Classical
set_option exponentiation.threshold 5000

variable {s : Scale} {B : RingHost.Bus s} (c : Code B)

set_option synthInstance.maxSize 1024 in
instance (s : Scale) : Finite (Stencil s) := by
  unfold Stencil
  infer_instance

abbrev privateTable : Kit 1 B.D :=
  Witness.table s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c)
    (B.kit.wt ∘ Alphabet.tile) (B.kit.charge ∘ Alphabet.tile) (fun a => B.kit.cheap a.tile)

abbrev Letter (B : RingHost.Bus s) := Witness.Letter s.mesoSize (Alphabet B)
abbrev Letter.row (a : Letter B) : Alphabet B := Witness.project s.mesoSize a
abbrev Label (B : RingHost.Bus s) := Option (Letter B)

instance letters (B : RingHost.Bus s) : Fintype (Letter B) := Fintype.ofFinite _

def Letter.display (a : Letter B) : Multiset (Label B) :=
  match a with
  | .inl z => if z.visible then {some a} else 0
  | .inr _ => {some a}

abbrev read (r : (privateTable c).R) : Letter B := eval r
abbrev pull (r : (privateTable c).R) : Alphabet B := (read c r).row
abbrev tag (r : (privateTable c).R) : Multiset (Label B) := (read c r).display

theorem tag_card (r : (privateTable c).R) : (tag c r).card ≤ 1 := by
  unfold tag
  cases read c r with
  | inl a => by_cases h : a.visible <;> simp [Letter.display,h]
  | inr b => simp [Letter.display]

theorem table_size (x) (v : (privateTable c).Cfg x) : v.rows.card ≤ s.mesoSize :=
  JoinPanel.size _ _ _ _ _ _ x v

theorem table_count : Nat.card (privateTable c).R ≤ 2^s.B 200 :=
  Witness.records _ _ _ _ _ _ _ _ le_rfl
    ((Alphabet.card c).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide : 155 ≤ 199))))

include c in
theorem label_count : Fintype.card (Label B) ≤ 2^s.B 200 := by
  rw [Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_sum,Witness.W,Env.card,
    BadPanel.Label,@Nat.card_prod (Alphabet B) _]
  have h := Alphabet.card c
  have hc : Nat.card (Map.RootCheck.Label s.mesoSize) ≤ (s.mesoSize+1+2)^45 * 2 := Map.RootCheck.card
  diag_bound s [h,hc]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! In a genuine part all letters agree on the selected dart and key.
Its unique marked site is visible. Its record is present in the display
even if every other site is hidden. An exceptional display accounts for
the whole singleton configuration. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open JoinPanel
open scoped Classical

variable {s : Scale} {B : RingHost.Bus s} {V : Type} (c : Code B)
local notation "U" => privateTable c

structure GroupFacts (f : V → Alphabet B) : Prop where
  anchor (v w : V) : (f v).anchor = (f w).anchor
  key (v w : V) : (f v).key = (f w).key
  root : ∃! v, (f v).root = some 0
  visible (v : V) : (f v).root ≠ none → (f v).visible

theorem input_facts (G : Map V) (f : V → Alphabet B)
    (h : Witness.Input s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c) G f) :
    GroupFacts f := by
  obtain ⟨_,_,hc,hr,_,ok,_⟩ := h
  refine ⟨?_,?_,hr,fun v hv => Alphabet.root_visible (ok v) hv⟩
  · exact fun v w => (hc v w).const (Alphabet.anchor ∘ f)
      (fun d => ((ok d.1).2.2.2 d.2).1)
  · exact fun v w => (hc v w).const (Alphabet.key ∘ f)
      (fun d => ((ok d.1).2.2.2 d.2).2.1)

abbrev GroupChecked [Finite V] (r : V → (U).R) :=
  Witness.Checked s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c)
    (B.kit.wt ∘ Alphabet.tile) (B.kit.charge ∘ Alphabet.tile) (fun a => B.kit.cheap a.tile) r

theorem checked_facts [Finite V] (r : V → (U).R) (hne : Nonempty V)
    (h : GroupChecked c r) : GroupFacts (pull c ∘ r) := by
  obtain ⟨G,⟨hi,_⟩,_⟩ := Witness.recover s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c)
    (B.kit.wt ∘ Alphabet.tile) (B.kit.charge ∘ Alphabet.tile) (fun a => B.kit.cheap a.tile)
    r hne (fun _ h => Alphabet.same_dir h) h
  exact input_facts c G _ hi

/-- A right letter accounts for its complete panel, including multiplicity. -/
theorem valid_right {m : Multiset (U).R} (h : (U).Valid (fun _ => false) m) {r : (U).R} (hr : r ∈ m)
    {y} (eq : read c r = .inr y) : m = {r} := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨x,hx⟩ := Multiset.mem_tab.mp hr
  let z : (U).Cfg (fun _ => false) := ⟨Multiset.tab f,h⟩
  obtain ⟨H,⟨_,_,_,_,dec⟩,_⟩ := Split.decode (M := s.mesoSize)
    Alphabet.dir Alphabet.root (Alphabet.Test c)
    (Witness.accept s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c))
    (B.kit.wt ∘ Alphabet.tile ∘ Witness.project s.mesoSize)
    (B.kit.charge ∘ Alphabet.tile ∘ Witness.project s.mesoSize)
    (fun a => B.kit.cheap (Witness.project s.mesoSize a).tile) _ z f rfl
  rcases dec with ⟨k,g,hg,_⟩|⟨_,_,_,ne,sub,_⟩
  · exact (Sum.inr_ne_inl (eq.symm.trans ((congrArg (read c) hx.symm).trans (congrFun hg x)))).elim
  · have card : (Multiset.tab f).card = 1 := by
      rw [Multiset.card_tab,Nat.card_eq_one_iff_unique]
      exact ⟨sub,ne⟩
    obtain ⟨q,hq⟩ := Multiset.card_eq_one.mp card
    rw [hq] at hr ⊢
    rw [Multiset.mem_singleton.mp hr]

structure LeftFacts (m : Multiset (U).R) : Prop where
  anchor (r) : r ∈ m → ∀ q ∈ m, (pull c r).anchor = (pull c q).anchor
  key (r) : r ∈ m → ∀ q ∈ m, (pull c r).key = (pull c q).key
  root : ∃! r, r ∈ m ∧ (pull c r).root = some 0
  count : (m.map (Alphabet.root ∘ pull c)).count (some 0) = 1
  visible (r) : r ∈ m → (pull c r).root ≠ none → (pull c r).visible
  display : ∃ r ∈ m, (pull c r).root = some 0 ∧ (pull c r).visible ∧
    some (.inl (pull c r)) ∈ m.bind (tag c)

theorem valid_left {m : Multiset (U).R} (h : (U).Valid (fun _ => false) m)
    (left : ∀ r ∈ m, ∃ a, read c r = .inl a) : LeftFacts c m := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  have hl (v) : read c (f v) = .inl (pull c (f v)) := by
    obtain ⟨a,ha⟩ := left _ (Multiset.mem_tab.mpr ⟨v,rfl⟩)
    unfold pull
    rw [ha]
    rfl
  have p := checked_facts c f (h.nonempty rfl) (Or.inl ⟨hl,h⟩)
  obtain ⟨x,hx,uniq⟩ := p.root
  have vis : (pull c (f x)).visible := p.visible x (by rw [hx]; simp)
  have mem : f x ∈ Multiset.tab f := Multiset.mem_tab.mpr ⟨x,rfl⟩
  refine ⟨?_,?_,⟨f x,⟨mem,hx⟩,?_⟩,?_,?_,f x,mem,hx,vis,?_⟩
  · intro r hr q hq
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hr
    obtain ⟨w,rfl⟩ := Multiset.mem_tab.mp hq
    exact p.anchor v w
  · intro r hr q hq
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hr
    obtain ⟨w,rfl⟩ := Multiset.mem_tab.mp hq
    exact p.key v w
  · rintro r ⟨hr,er⟩
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hr
    exact congrArg f (uniq v er)
  · rw [Multiset.map_tab,Multiset.count_tab,Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun v w => Subtype.ext ((uniq _ v.2).trans (uniq _ w.2).symm)⟩,⟨⟨x,hx⟩⟩⟩
  · intro r hr
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hr
    exact p.visible v
  · refine Multiset.mem_bind.mpr ⟨f x,mem,?_⟩
    unfold tag
    rw [hl]
    simp [Letter.display,vis]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! Queries stated entirely in terms of the public display. An exceptional
letter, when present, accounts for the full private configuration. An ordinary
letter identifies its key and anchor even for the undisplayed vertices. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open JoinPanel
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} (c : Code B)
local notation "U" => privateTable c

theorem mem_tag_iff {r : (U).R} {z : Label B} :
    z ∈ tag c r ↔ z = some (read c r) ∧
      ((pull c r).visible ∨ ∃ y, read c r = .inr y) := by
  unfold tag pull
  cases read c r with
  | inl a => by_cases h : a.visible <;> simp [Letter.display,Letter.row,Witness.project,h]
  | inr y => simp [Letter.display]

theorem right_tag {m : Multiset (U).R} (h : (U).Valid (fun _ => false) m)
    {y} (hy : some (.inr y) ∈ m.bind (tag c)) :
    (∃ r, m = {r} ∧ read c r = .inr y) ∧ m.bind (tag c) = {some (.inr y)} ∧
      Witness.accept s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c) y := by
  obtain ⟨r,hr,tagged⟩ := Multiset.mem_bind.mp hy
  have eq := (Option.some.inj ((mem_tag_iff c).mp tagged).1).symm
  obtain rfl := valid_right c h hr eq
  refine ⟨⟨r,rfl,eq⟩,?_,?_⟩
  · simp [tag,eq,Letter.display]
  · exact (Witness.single_read s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c)
      (B.kit.wt ∘ Alphabet.tile) (B.kit.charge ∘ Alphabet.tile) (fun a => B.kit.cheap a.tile)
      y r eq h).1

theorem left_tag {m : Multiset (U).R} (h : (U).Valid (fun _ => false) m)
    {a} (ha : some (.inl a) ∈ m.bind (tag c)) :
    LeftFacts c m ∧ a.visible ∧ (∃ r ∈ m, read c r = .inl a) ∧
      ∀ q ∈ m, (pull c q).anchor = a.anchor ∧ (pull c q).key = a.key := by
  obtain ⟨r,hr,tagged⟩ := Multiset.mem_bind.mp ha
  obtain ⟨he,hv⟩ := (mem_tag_iff c).mp tagged
  have eq := (Option.some.inj he).symm
  have e : pull c r = a := by unfold pull; rw [eq]; rfl
  have all (q) (hq : q ∈ m) : ∃ b, read c q = .inl b := by
    cases hb : read c q with
    | inl b => exact ⟨b,rfl⟩
    | inr y =>
      rw [valid_right c h hq hb] at hr
      have rq := Multiset.mem_singleton.mp hr
      exact (Sum.inr_ne_inl (hb.symm.trans (rq ▸ eq))).elim
  have p := valid_left c h all
  refine ⟨p,?_,⟨r,hr,eq⟩,fun q hq => ?_⟩
  · simpa [eq,e] using hv
  · exact ⟨(p.anchor q hq r hr).trans (congrArg Alphabet.anchor e),
      (p.key q hq r hr).trans (congrArg Alphabet.key e)⟩

theorem has_tag {m : Multiset (U).R} (h : (U).Valid (fun _ => false) m) :
    ∃ a : Letter B, some a ∈ m.bind (tag c) := by
  by_cases hl : ∀ r ∈ m, ∃ a, read c r = .inl a
  · obtain ⟨r,_,_,_,hr⟩ := (valid_left c h hl).display
    exact ⟨_,hr⟩
  push Not at hl
  obtain ⟨r,hr,hn⟩ := hl
  cases e : read c r with
  | inl a => exact (hn _ e).elim
  | inr y => exact ⟨.inr y,Multiset.mem_bind.mpr ⟨r,hr,by simp [tag,e,Letter.display]⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! The public check for an exceptional part reads only the displayed
exceptional letters. Ordinary letters contribute no ports to this sum. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open JoinPanel
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s}

abbrev BadLetter (B : RingHost.Bus s) := Witness.W s.mesoSize (Alphabet B)

def badLetter : Label B → Option (BadLetter B)
  | some (.inr y) => some y
  | _ => none

def badRoot (y : BadLetter B) := y.self.1.root

theorem badLetter_eq {z : Label B} {y : BadLetter B} :
    badLetter z = some y ↔ z = some (.inr y) := by
  rcases z with _|(_|a) <;> simp [badLetter]

theorem mem_badLetter {m : Multiset (Label B)} {y : BadLetter B} :
    y ∈ m.filterMap badLetter ↔ some (.inr y) ∈ m := by
  simp [Multiset.mem_filterMap,badLetter_eq]

abbrev badAccept (c : Code B) :=
  Witness.accept s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c)

theorem bad_root_exists (c : Code B) (m : Multiset (BadLetter B))
    (ha : ∀ y ∈ m, badAccept c y) (hne : m ≠ 0) (hb : Bal Env.sock m)
    (hr : (m.map badRoot).count (some 0) ≤ 1) :
    ∃ y ∈ m, badRoot y = some 0 := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  have ne : Nonempty V := by
    obtain ⟨_,hx⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨v,_⟩ := Multiset.mem_tab.mp hx
    exact ⟨v⟩
  have ok (v) := ha _ (Multiset.mem_tab.mpr ⟨v,rfl⟩)
  obtain ⟨k,hk⟩ := Witness.common_offset s.mesoSize Alphabet.dir Alphabet.root
    (Alphabet.Test c) f ok hb hr (fun _ h => Alphabet.same_dir h)
  obtain ⟨G,⟨_,_,_,_,root,_⟩,_⟩ := Witness.recover_bad s.mesoSize
    Alphabet.dir Alphabet.root (Alphabet.Test c) f k hk ok ne hb hr
  obtain ⟨v,hv⟩ := root.exists
  exact ⟨f v,Multiset.mem_tab.mpr ⟨v,rfl⟩,hv⟩

theorem bad_from_tab {V : Type} [Finite V] (c : Code B)
    (r : V → (privateTable c).R) (f : V → BadLetter B)
    (h : ∀ v, read c (r v) = .inr (f v)) :
    ((Multiset.tab r).bind (tag c)).filterMap badLetter = Multiset.tab f := by
  let := Fintype.ofFinite V
  have eq : (Multiset.tab r).bind (tag c) = Multiset.tab (fun v => some (.inr (f v))) := by
    rw [Multiset.bind,Multiset.map_tab]
    change (Multiset.tab fun i => tag c (r i)).sum = _
    rw [Multiset.sum_tab,Multiset.tab_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [tag,h,Letter.display]
  have drop : ∀ m : Multiset (BadLetter B),
      (m.map (fun y => some (.inr y : Letter B))).filterMap badLetter = m := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp [badLetter,ih]
  rw [eq]
  simpa only [Multiset.map_tab] using drop (Multiset.tab f)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
