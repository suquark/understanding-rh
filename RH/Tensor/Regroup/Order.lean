module
public import RH.Tensor.Separation.SeparatorConstruction

/-! Only identities change with the public ranking. Volumes, degrees,
tree depths and sums keep their numerical values. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep

open Function
variable {M N t : ℕ} (e : Fin M ↪o Fin N)

include e in
theorem size : M ≤ N := by
  simpa using Fintype.card_le_of_injective _ e.injective

def header (a : Round.Header M) : Round.Header N :=
  (e a.1, a.2.1.castLE (Nat.succ_le_succ (size e)),
    a.2.2.1.castLE (Nat.succ_le_succ (Nat.mul_le_mul_left 4 (size e))),
    e ∘ Round.targetsOf a)

def row (a : Block.Row M 4 Round.Stat) : Block.Row N 4 Round.Stat :=
  ((a.1.1.castLE (size e),a.1.2),fun s =>
    (a.2 s).castLE (Nat.succ_le_succ (Nat.mul_le_mul_right 4 (size e))))

def round (a : Round.Label M) : Round.Label N := (header e a.1, row e a.2)
def label (a : Label M t) : Label N t := round e ∘ a
def entry (a : Fin M × Label M t) : Fin N × Label N t := (e a.1,label e a.2)

theorem header_injective : Injective (header e) := by
  intro a b h
  have p := Prod.mk.inj h
  refine Prod.ext (e.injective p.1) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) ?_))
  · exact congrArg (@Fin.val (N+1)) (Prod.mk.inj p.2).1
  · exact congrArg (@Fin.val (4*N+1)) (Prod.mk.inj (Prod.mk.inj p.2).2).1
  · exact funext fun i => e.injective (congrFun (Prod.mk.inj (Prod.mk.inj p.2).2).2 i)

theorem row_injective : Injective (row e) := by
  intro a b h
  have p := Prod.mk.inj h
  exact Prod.ext (Prod.ext (Fin.ext (congrArg (@Fin.val N) (Prod.mk.inj p.1).1))
    (Prod.mk.inj p.1).2) (funext fun s => Fin.ext (congrArg (@Fin.val (N*4+1)) (congrFun p.2 s)))

theorem round_injective : Injective (round e) := fun _ _ h =>
  Prod.ext (header_injective e (Prod.mk.inj h).1) (row_injective e (Prod.mk.inj h).2)

theorem label_injective : Injective (label (t:=t) e) :=
  fun _ _ h => funext fun i => round_injective e (congrFun h i)

theorem entry_injective : Injective (entry (t:=t) e) := fun _ _ h =>
  Prod.ext (e.injective (Prod.mk.inj h).1) (label_injective e (Prod.mk.inj h).2)

@[simp] theorem before (i : Fin (t+1)) (a : Fin M × Label M t) :
    Separator.before i (entry e a) = e (Separator.before i a) := by
  cases i using Fin.cases <;> rfl

theorem counts (Q : ℕ) (i : Fin M) (a : Round.Header M)
    (j : Fin M) (b : Round.Header M) (s : Round.DartStat) :
    Round.counts Q (e i) (header e a) (e j) (header e b) s ↔ Round.counts Q i a j b s := by
  cases s with
  | none => rfl
  | some s =>
    cases s <;>
      simp [Round.counts, Round.selected, Covers, Before, Round.loadOf, Round.volOf,
        Round.degOf, header, Round.targetsOf, e.injective.eq_iff]

theorem weight (Q : ℕ) (x : Env (Fin M × Round.Header M)) :
    Round.weight Q (x.map fun a => (e a.1, header e a.2)) = Round.weight Q x := by
  classical
  funext s
  cases s with
  | none => rfl
  | some s =>
    simp only [Round.weight, Env.self_map, Env.nbr_map]
    apply Finset.sum_congr rfl
    intro i hi
    exact if_congr (and_congr (not_congr e.injective.eq_iff) (counts e _ _ _ _ _ _)) rfl rfl

theorem check (Q : ℕ) (i : Fin M) (a : Round.Header M) (z : Round.Stat → ℕ) :
    Round.Check Q (e i) (header e a) z ↔ Round.Check Q i a z := by
  simp [Round.Check, Round.loadOf, Round.volOf, Round.degOf, Round.listed, Fresh, Pick,
    header, Round.targetsOf, e.injective.eq_iff]

theorem mask (x : Env (Fin M × Block.Row M 4 Round.Stat)) :
    Block.mask (x.map fun a => (e a.1, row e a.2)) = (Block.mask x).map (row e) := by
  refine Env.ext rfl ?_
  funext i
  simp only [Block.mask, Env.self_map, Env.nbr_map, e.injective.eq_iff]
  split <;> rfl

theorem block (x : Env (Block.Row M 4 Round.Stat)) (r : Bool) (w : Round.Stat → ℕ) :
    Block.Check (x.map (row e)) r w ↔ Block.Check x r w := by
  rfl

def step (a : Fin M × Fin M × Round.Label M) :
    Fin N × Fin N × Round.Label N := (e a.1, e a.2.1, round e a.2.2)

theorem test_round (Q : ℕ) (x : Env (Fin M × Fin M × Round.Label M)) :
    Round.Test Q (x.map (step e)) ↔ Round.Test Q x := by
  let h (a : Fin M × Fin M × Round.Label M) := (a.2.1,a.2.2.1)
  let r (a : Fin M × Fin M × Round.Label M) := (a.2.1,a.2.2.2)
  have hh : (x.map (step e)).map (fun a => (a.2.1,a.2.2.1)) =
      (x.map h).map (fun a => (e a.1,header e a.2)) := rfl
  have hr : (x.map (step e)).map (fun a => (a.2.1,a.2.2.2)) =
      (x.map r).map (fun a => (e a.1,row e a.2)) := rfl
  unfold Round.Test Block.Test
  simp only [hh, hr, Round.system, weight, mask, block, Env.self_map, Env.nbr_map,
    step, e.injective.eq_iff, (header_injective e).eq_iff, check]
  rfl

theorem test (Q : ℕ) (x : Env (Fin M × Label M t)) :
    Separator.Test Q (x.map (entry e)) ↔ Separator.Test Q x := by
  apply forall_congr'
  intro i
  have eq : (x.map (entry e)).map
      (fun r => (r.1, Separator.before i.castSucc r, r.2 i)) =
      (x.map (fun r => (r.1,Separator.before i.castSucc r,r.2 i))).map (step e) := by
    apply Env.ext
    · exact Prod.ext rfl (Prod.ext (before e i.castSucc x.self) rfl)
    · funext j
      exact Prod.ext (Prod.ext rfl (Prod.ext (before e i.castSucc (x.nbr j).1) rfl)) rfl
  rw [eq]
  exact test_round e _ _

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! A tag can be shortened exactly when its names occur in the dictionary
and its ordinary integer fields fit the smaller bounds. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
variable {M N t : ℕ} (e : Fin M ↪o Fin N)

structure Fits (r : Round.Label N) : Prop where
  next : Round.merge r ∈ Set.range e
  trial (k : Trial) : Round.targetsOf r.1 k ∈ Set.range e
  volume : Round.volOf r.1 ≤ M
  degree : Round.degOf r.1 ≤ 4*M
  depth : Parent.depth r.2.1 < M
  total (s : Round.Stat) : (r.2.2 s).val ≤ M*4

theorem round_range_iff (r : Round.Label N) :
    r ∈ Set.range (round e) ↔ Fits e r := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a.1.1,rfl⟩, fun k => ⟨Round.targetsOf a.1 k,rfl⟩,
      Nat.le_of_lt_succ a.1.2.1.isLt, Nat.le_of_lt_succ a.1.2.2.1.isLt,
      a.2.1.1.isLt, fun s => Nat.le_of_lt_succ (a.2.2 s).isLt⟩
  · rintro ⟨⟨x,hx⟩,hy,hv,hd,hp,hs⟩
    choose y eq using hy
    let a : Round.Header M := (x,⟨_,Nat.lt_succ_of_le hv⟩,⟨_,Nat.lt_succ_of_le hd⟩,y)
    let b : Block.Row M 4 Round.Stat :=
      ((⟨_,hp⟩,r.2.1.2),fun s => ⟨_,Nat.lt_succ_of_le (hs s)⟩)
    refine ⟨(a,b), Prod.ext ?_ rfl⟩
    exact Prod.ext hx (Prod.ext rfl (Prod.ext rfl (funext eq)))

theorem range_iff (a : Label N t) :
    a ∈ Set.range (label e) ↔ ∀ i, Fits e (a i) := by
  constructor
  · rintro ⟨a,rfl⟩ i
    exact (round_range_iff e _).mp ⟨a i,rfl⟩
  · intro h
    choose b hb using fun i => (round_range_iff e (a i)).mpr (h i)
    exact ⟨b,funext hb⟩

theorem entry_range_iff (a : Fin N × Label N t) :
    a ∈ Set.range (entry e) ↔ a.1 ∈ Set.range e ∧ ∀ i, Fits e (a.2 i) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a.1,rfl⟩,(range_iff e _).mp ⟨a.2,rfl⟩⟩
  · rintro ⟨⟨n,hn⟩,h⟩
    obtain ⟨b,hb⟩ := (range_iff e a.2).mpr h
    exact ⟨(n,b),Prod.ext hn hb⟩

theorem unique_entry {a : Fin N × Label N t} (h : a.1 ∈ Set.range e)
    (fit : ∀ i, Fits e (a.2 i)) : ∃! b, entry e b = a := by
  obtain ⟨b,hb⟩ := (entry_range_iff e a).mpr ⟨h,fit⟩
  exact ⟨b,hb,fun c hc => entry_injective e (hc.trans hb.symm)⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! A dart between distinct final blocks never has two equal previous
names. Its neighbour contributes only a name, successor name and load.
The parent and subtree checks see a stub there. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function
variable {M N t : ℕ}
abbrev Item (M t : ℕ) := Fin M × Label M t
abbrev Frame (M : ℕ) := Fin M × Fin M × Round.Label M

def stage (x : Item M t) (i : Fin t) : Frame M :=
  (x.1, Separator.before i.castSucc x,x.2 i)

def last (x : Item M t) := Separator.before (Fin.last t) x

theorem same_last {Q : ℕ} {x : Env (Item M t)} (h : Separator.Test Q x)
    (a : Port) (j : Fin (t+1))
    (he : Separator.before j (x.nbr a).1 = Separator.before j x.self) :
    last (x.nbr a).1 = last x.self := by
  have step (i : Fin t) (hi : Separator.before i.castSucc (x.nbr a).1 =
      Separator.before i.castSucc x.self) :
      Separator.before i.succ (x.nbr a).1 = Separator.before i.succ x.self :=
    congrArg Prod.fst (((h i).1 a hi).symm)
  have all (i : Fin (t+1)) (hi : j ≤ i) :
      Separator.before i (x.nbr a).1 = Separator.before i x.self := by
    induction i using Fin.induction with
    | zero =>
      have e : j = 0 := le_antisymm hi (Fin.zero_le _)
      rwa [← e]
    | succ i ih =>
      rcases hi.eq_or_lt with e|lt
      · rwa [← e]
      exact step i (ih (Nat.le_of_lt_succ (show j.val < i.val+1 from lt)))
  exact all _ (Fin.le_last j)

abbrev History (M t Q : ℕ) :=
  (Fin (t+1) → Fin M) × (Fin t → Fin (Q*(4*M)+M+1))

def history (Q : ℕ) (x : Item M t) : History M t Q :=
  (fun i => Separator.before i x, fun i =>
    ⟨Round.loadOf Q (x.2 i).1, Nat.lt_succ_of_le <| Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (x.2 i).1.2.2.1.isLt))
      (Nat.le_of_lt_succ (x.2 i).1.2.1.isLt)⟩)

def raise (e : Fin M ↪o Fin N) (Q : ℕ) (h : History M t Q) : History N t Q :=
  (e ∘ h.1, fun i => (h.2 i).castLE (Nat.succ_le_succ
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (size e))) (size e))))

theorem history_entry (e : Fin M ↪o Fin N) (Q : ℕ) (x : Item M t) :
    history Q (entry e x) = raise e Q (history Q x) :=
  Prod.ext (funext (fun i => before e i x)) rfl

theorem raise_injective (e : Fin M ↪o Fin N) (Q : ℕ) : Injective (raise (t:=t) e Q) := by
  intro x y h
  exact Prod.ext (funext fun i => e.injective (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Fin.ext (congrArg (@Fin.val (Q*(4*N)+N+1)) (congrFun (congrArg Prod.snd h) i)))

private theorem counts_eq {Q : ℕ} (i : Fin M) (a : Round.Header M)
    {x y : Round.Header M} (h : x.1 = y.1) (h' : Round.loadOf Q x = Round.loadOf Q y)
    (j : Fin M) (s : Round.DartStat) :
    Round.counts Q i a j x s ↔ Round.counts Q i a j y s := by
  cases s <;> simp [Round.counts, h, h']

private theorem transfer_round {Q : ℕ} {x y : Env (Frame M)}
    (hs : x.self = y.self)
    (hn : ∀ i, (x.nbr i).1.2.1 = (y.nbr i).1.2.1)
    (hm : ∀ i, (x.nbr i).1.2.2.1.1 = (y.nbr i).1.2.2.1.1)
    (hl : ∀ i, Round.loadOf Q (x.nbr i).1.2.2.1 = Round.loadOf Q (y.nbr i).1.2.2.1)
    (hi : ∀ i, (x.nbr i).1.2.1 = x.self.2.1 → x.nbr i = y.nbr i) :
    Round.Test Q x ↔ Round.Test Q y := by
  classical
  let h (a : Frame M) := (a.2.1,a.2.2.1)
  let r (a : Frame M) := (a.2.1,a.2.2.2)
  have mask_eq : Block.mask (x.map r) = Block.mask (y.map r) := by
    refine Env.ext (congrArg (fun a : Frame M => a.2.2.2) hs) ?_
    funext i
    simp only [Block.mask,Env.self_map,Env.nbr_map,r]
    by_cases eq : (x.nbr i).1.2.1 = x.self.2.1
    · simp only [hi i eq,hs]
      rfl
    · simp only [← hn i,← hs,eq,ite_false]
  have wt : Round.weight Q (x.map h) = Round.weight Q (y.map h) := by
    funext s
    cases s with
    | none => rfl
    | some s =>
      simp only [Round.weight,Env.self_map,Env.nbr_map,h]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hs, hn i]
      exact if_congr (and_congr Iff.rfl (counts_eq _ _ (hm i) (hl i) _ _)) rfl rfl
  unfold Round.Test Block.Test
  dsimp only [Round.system]
  rw [mask_eq, wt]
  refine and_congr (forall_congr' fun i => ?_) ?_
  · simp only [Env.self_map,Env.nbr_map]
    by_cases eq : (x.nbr i).1.2.1 = x.self.2.1
    · rw [hi i eq,hs]
    · simp only [← hn i,← hs,eq,false_implies]
  · simp only [Env.self_map,hs,h,r]
    rfl

theorem test_of_history {Q : ℕ} {x y : Env (Item M t)}
    (h : Separator.Test Q x) (hs : x.self = y.self)
    (hist : ∀ a, history Q (x.nbr a).1 = history Q (y.nbr a).1)
    (inside : ∀ a, last (x.nbr a).1 = last x.self → x.nbr a = y.nbr a) :
    Separator.Test Q y := by
  intro i
  have names (a : Port) (k : Fin (t+1)) :
      Separator.before k (x.nbr a).1 = Separator.before k (y.nbr a).1 :=
    congrFun (congrArg Prod.fst (hist a)) k
  have loads (a : Port) : Round.loadOf Q ((x.nbr a).1.2 i).1 =
      Round.loadOf Q ((y.nbr a).1.2 i).1 :=
    congrArg Fin.val (congrFun (congrArg Prod.snd (hist a)) i)
  exact (transfer_round (Q:=Q) (x:=x.map (fun z => stage z i)) (y:=y.map (fun z => stage z i))
    (congrArg (fun z => stage z i) hs) (fun a => names a i.castSucc)
    (fun a => names a i.succ) loads (fun a ha =>
      congrArg (onDart (fun z => stage z i)) (inside a (same_last h a i.castSucc ha)))).mp (h i)

theorem history_iff (Q : ℕ) {x y : Env (Item M t)}
    (hs : x.self = y.self)
    (hist : ∀ a, history Q (x.nbr a).1 = history Q (y.nbr a).1)
    (inside : ∀ a, last (x.nbr a).1 = last x.self → x.nbr a = y.nbr a) :
    Separator.Test Q x ↔ Separator.Test Q y := by
  refine ⟨fun h => test_of_history h hs hist inside,
    fun h => test_of_history h hs.symm (fun a => (hist a).symm) ?_⟩
  intro a ha
  have eq : last (x.nbr a).1 = last (y.nbr a).1 :=
    congrFun (congrArg Prod.fst (hist a)) (Fin.last t)
  exact (inside a (eq.trans (ha.trans (congrArg last hs.symm)))).symm

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end
