module
public import RH.Tensor.Regroup.Order

/-! Numerical fields in one round depend on the current component size.
For the list of trial names, only the current name and names at opposite
ends of incident darts can occur. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function
variable {V : Type} [Fintype V] {M N t Q : ℕ} {G : Map V} {n p : V → Fin N}
  {c : V → Round.Label N}

theorem history_range_iff (e : Fin M ↪o Fin N) (h : History N t Q) :
    h ∈ Set.range (raise e Q) ↔
      (∀ i, h.1 i ∈ Set.range e) ∧ (∀ i, (h.2 i).val ≤ Q*(4*M)+M) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨fun i => ⟨u.1 i,rfl⟩, fun i => Nat.le_of_lt_succ (u.2 i).isLt⟩
  · rintro ⟨hn,hb⟩
    choose x hx using hn
    exact ⟨(x,fun i => ⟨_,Nat.lt_succ_of_le (hb i)⟩),Prod.ext (funext hx) rfl⟩

theorem round_stats (hn : Injective n) (hp : Led G n p) (hc : Round.Valid G n p Q c)
    (v : V) :
    Round.volOf (c v).1 = vol p (p v) ∧
    Round.degOf (c v).1 = degree G p (p v) ∧
    ∀ k, Round.targetsOf (c v).1 k = p v ∨
      ∃ d : Dart V, p d.1 = p v ∧ p (G.flip d).1 = Round.targetsOf (c v).1 k := by
  have small (i) : vol p i ≤ N := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f,hf,_⟩ := rule G p Q
  let a (i) : Round.Header N := (f i, ⟨_,Nat.lt_succ_of_le (small i)⟩,
    ⟨_,Nat.lt_succ_of_le ((degree_le G p i).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    names (tally G p Q f i) i)
  have base : Block.Solution (Round.system N Q) G p a :=
    (Round.solution_iff ..).mpr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩
  have valid : Block.Valid (Round.system N Q) G n p c := hc
  obtain ⟨b,hb,eq⟩ := valid.solution hn hp a base
  obtain ⟨hv,hd,ht,_⟩ := (Round.solution_iff ..).mp hb
  rw [show (c v).1 = b (p v) from congrFun eq v]
  refine ⟨hv _,hd _,fun k => ?_⟩
  let w := tally G p Q (fun j => (b j).1) (p v)
  have zero : w (p v) = 0 := ite_eq_right (by simp [Before])
  rcases ((names_check zero _).mpr (ht (p v))).1 k with h|h
  · exact .inl h
  right
  have pos := h.1
  unfold w tally at pos
  split at pos
  · obtain ⟨d,h₁,_,h₂⟩ := dart_of_pos pos
    exact ⟨d,h₁,h₂⟩
  · omega

/-- Recompute the same aggregate on the small bound, then use uniqueness
at the large bound to identify every counter and the parent distance. -/
theorem row_range (e : Fin M ↪o Fin N) (hn : Injective n) (hp : Led G n p)
    (hc : Round.Valid G n p Q c) (v : V) (hm : vol p (p v) ≤ M) :
    (c v).2 ∈ Set.range (row e) := by
  classical
  let X := {u // p u = p v}
  let G' := G.induce (p · = p v)
  let root := fun i : X => decide (n i = p i)
  let w := fun i : X => Block.pay (Round.system N Q) G p (fun v => (c v).1) i
  have hw : ∀ i s, w i s ≤ 4 := fun _ _ => (Round.system N Q).bound ..
  have sizeX : Nat.card X ≤ M := (vol_card p (p v)).symm.le.trans hm
  let ref : X := ⟨v,rfl⟩
  have hr : ∃! x, root x = true := Block.fiberRoot hn hp (p v) ref
  obtain ⟨a,ha,_⟩ := Block.vector G' root sizeX hr (hp.part (p v)) w hw
  have hi := Block.vector G' root (sizeX.trans (size e)) hr (hp.part (p v)) w hw
  have valid : Block.Valid (Round.system N Q) G n p c := hc
  have full : ∀ x, Block.Check (G'.env (row e ∘ a) x) (root x) (w x) :=
    fun x => (block e _ _ _).mpr (ha x)
  have original : ∀ x, Block.Check (G'.env (fun u => (c u).2) x) (root x) (w x) :=
    (Block.checks_iff ..).mp valid.chk (p v)
  exact ⟨a ref, congrFun (hi.unique full original) ref⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! In a valid graph the original names in the final block and the
outside histories displayed on its cuts suffice for all its records. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function
variable {V : Type} [Fintype V] {M N t Q : ℕ} {G : Map V}
  {n : V → Fin N} {c : V → Label N t}

def name (n : V → Fin N) (c : V → Label N t) (i : Fin (t+1)) (v : V) :=
  Separator.before i (n v,c v)

abbrev part (n : V → Fin N) (c : V → Label N t) := name n c (Fin.last t)

omit [Fintype V] in
theorem at_round (h : Valid G n Q c) (i : Fin t) :
    Round.Valid G n (name n c i.castSucc) Q (fun v => c v i) :=
  fun v => h v i

theorem leaders (hn : Injective n) (h : Valid G n Q c) (i : Fin (t+1)) :
    Led G n (name n c i) := by
  induction i using Fin.induction with
  | zero => exact Led.base G n hn
  | succ i ih =>
    obtain ⟨u,f,_,only,step,eq⟩ := Round.record Q hn ih
    have same : name n c i.succ = fun v => f (name n c i.castSucc v) := by
      funext v
      exact (congrArg Round.merge (congrFun (only _ (at_round h i)) v)).trans (eq v)
    rw [same]
    exact step.led ih

theorem coarser (hn : Injective n) (h : Valid G n Q c) (i : Fin (t+1))
    {v w : V} (eq : name n c i v = name n c i w) :
    part n c v = part n c w := by
  have all (j : Fin (t+1)) (hj : i ≤ j) : name n c j v = name n c j w := by
    induction j using Fin.induction with
    | zero =>
      have a : i = 0 := le_antisymm hj (Fin.zero_le _)
      rwa [←a]
    | succ j ih =>
      rcases hj.eq_or_lt with a|lt
      · rwa [←a]
      have hj' : i ≤ j.castSucc := Nat.le_of_lt_succ (show i.val < j.val + 1 from lt)
      have valid : Block.Valid (Round.system N Q) G n (name n c j.castSucc)
          (fun v => c v j) := at_round h j
      exact congrArg Prod.fst (valid.agree (leaders hn h j.castSucc) v w (ih hj'))
  exact all _ (Fin.le_last i)

theorem volume_le (hn : Injective n) (h : Valid G n Q c)
    (i : Fin (t+1)) (v : V) :
    vol (name n c i) (name n c i v) ≤ Nat.card {w // part n c w = part n c v} := by
  rw [vol_card]
  let f (w : {w // name n c i w = name n c i v}) :
      {w // part n c w = part n c v} := ⟨w,coarser hn h i w.property⟩
  exact Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (congrArg (fun z : {w // part n c w = part n c v} => z.val) he))

theorem load_le (hn : Injective n) (h : Valid G n Q c)
    {v : V} (hm : Nat.card {w // part n c w = part n c v} ≤ M)
    (i : Fin t) :
    Round.loadOf Q (c v i).1 ≤ Q*(4*M)+M := by
  obtain ⟨hv,hd,_⟩ := round_stats hn (leaders hn h i.castSucc) (at_round h i) v
  have b := (volume_le hn h i.castSucc v).trans hm
  exact Nat.add_le_add (Nat.mul_le_mul_left _
    (hd.le.trans ((degree_le ..).trans (Nat.mul_le_mul_left _ b)))) (hv.le.trans b)

/-- The dictionary has no obligation to contain any trial list explicitly. -/
structure Dictionary (e : Fin M ↪o Fin N) (G : Map V) (n : V → Fin N)
    (c : V → Label N t) (v : V) : Prop where
  own (w : V) : part n c w = part n c v → n w ∈ Set.range e
  cut (d : Dart V) : part n c d.1 = part n c v →
    part n c (G.flip d).1 ≠ part n c v →
    ∀ j, name n c j (G.flip d).1 ∈ Set.range e

namespace Dictionary
variable {e : Fin M ↪o Fin N} {v : V}

theorem here (hd : Dictionary e G n c v) (hn : Injective n) (h : Valid G n Q c)
    {w : V} (hw : part n c w = part n c v) (j : Fin (t+1)) :
    name n c j w ∈ Set.range e := by
  obtain ⟨u,eq,hu⟩ := (leaders hn h j).leader w
  rw [←hu]
  exact hd.own u ((coarser hn h j eq).trans hw)

theorem there (hd : Dictionary e G n c v) (hn : Injective n) (h : Valid G n Q c)
    (d : Dart V) (hw : part n c d.1 = part n c v) (j : Fin (t+1)) :
    name n c j (G.flip d).1 ∈ Set.range e := by
  by_cases same : part n c (G.flip d).1 = part n c v
  · exact hd.here hn h same j
  · exact hd.cut d hw same j

theorem fits (hd : Dictionary e G n c v) (hn : Injective n) (h : Valid G n Q c)
    (hm : Nat.card {w // part n c w = part n c v} ≤ M)
    (i : Fin t) : Fits e (c v i) := by
  have a := leaders hn h i.castSucc
  have b := (volume_le hn h i.castSucc v).trans hm
  obtain ⟨hv,hdeg,ht⟩ := round_stats hn a (at_round h i) v
  obtain ⟨r,hr⟩ := row_range e hn a (at_round h i) v b
  refine ⟨hd.here hn h rfl i.succ, ?_, hv.le.trans b,
    hdeg.le.trans ((degree_le ..).trans (Nat.mul_le_mul_left _ b)), ?_, ?_⟩
  · intro k
    rcases ht k with hk | ⟨d,h₁,h₂⟩
    · exact hk.symm ▸ hd.here hn h rfl i.castSucc
    · rw [← h₂]
      exact hd.there hn h d (coarser hn h i.castSucc h₁) i.castSucc
  · rw [←hr]
    exact r.1.1.isLt
  · intro s
    rw [←hr]
    exact Nat.le_of_lt_succ (r.2 s).isLt

theorem shorten (hd : Dictionary e G n c v) (hn : Injective n) (h : Valid G n Q c)
    (hm : Nat.card {w // part n c w = part n c v} ≤ M) :
    ∃! x : Item M t, entry e x = (n v,c v) :=
  unique_entry e (hd.own v rfl) (hd.fits hn h hm)

theorem opposite (hd : Dictionary e G n c v) (hn : Injective n) (h : Valid G n Q c)
    (hm : ∀ x, Nat.card {w // part n c w = part n c x} ≤ M)
    (d : Dart V) (hw : part n c d.1 = part n c v) :
    ∃! y : History M t Q, raise e Q y = history Q (n (G.flip d).1,c (G.flip d).1) := by
  obtain ⟨y,hy⟩ := (history_range_iff e (history Q (n (G.flip d).1,c (G.flip d).1))).mpr
    ⟨hd.there hn h d hw,load_le hn h (hm _)⟩
  exact ⟨y,hy,fun _ eq => raise_injective e Q (eq.trans hy.symm)⟩
end Dictionary

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! A packet stores one full vertex label. Each port carries either the
full data on an internal edge, or just the other name and the history
of merger names and loads. No completion of a cut label is stored. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function
variable {M N t Q : ℕ}

abbrev Peer (M t Q : ℕ) := (Item M t × Port) ⊕ History M t Q
abbrev Packet (M t Q : ℕ) := Item M t × (Port → Peer M t Q)

def peer (Q : ℕ) (x : Item M t) (z : Item M t × Port) : Peer M t Q :=
  if last z.1 = last x then .inl z else .inr (history Q z.1)

def packet (Q : ℕ) (x : Env (Item M t)) : Packet M t Q :=
  (x.self,fun i => peer Q x.self (x.nbr i))

def expand (e : Fin M ↪o Fin N) (z : Packet M t Q) : Packet N t Q :=
  (entry e z.1,fun i => Sum.map (onDart (entry e)) (raise e Q) (z.2 i))

theorem expand_injective (e : Fin M ↪o Fin N) :
    Injective (expand (t:=t) (Q:=Q) e) := by
  intro x y h
  refine Prod.ext (entry_injective e (Prod.mk.inj h).1) (funext fun i => ?_)
  have hi : Injective (onDart (entry (t:=t) e)) := fun _ _ eq =>
    Prod.ext (entry_injective e (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  exact (hi.sumMap (raise_injective e Q)) (congrFun (Prod.mk.inj h).2 i)

theorem packet_map (e : Fin M ↪o Fin N) (Q : ℕ) (x : Env (Item M t)) :
    packet Q (x.map (entry e)) = expand e (packet Q x) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change peer Q (entry e x.self) (onDart (entry e) (x.nbr i)) =
    Sum.map _ _ (peer Q x.self (x.nbr i))
  simp only [peer,onDart,last,before,e.injective.eq_iff]
  by_cases h : Separator.before (Fin.last t) (x.nbr i).1 = Separator.before (Fin.last t) x.self
  · simp only [h,↓reduceIte]
    rfl
  · simp only [h,↓reduceIte,history_entry]
    rfl

theorem same_packet {x y : Env (Item M t)} (h : packet Q x = packet Q y) :
    Separator.Test Q x ↔ Separator.Test Q y := by
  have eq (i) : peer Q x.self (x.nbr i) = peer Q y.self (y.nbr i) :=
    congrFun (Prod.mk.inj h).2 i
  refine history_iff Q (Prod.mk.inj h).1 ?_ ?_
  · intro i
    specialize eq i
    unfold peer at eq
    split_ifs at eq
    · rw [Sum.inl.inj eq]
    · exact Sum.inr.inj eq
  · intro i hi
    specialize eq i
    rw [peer,ite_eq_left hi,peer] at eq
    split at eq
    · exact Sum.inl.inj eq
    · contradiction

/-- Completion is a predicate on the short record. No choice of completion
appears in the public or private row of the resulting table. -/
def accepts (z : Packet M t Q) : Prop :=
  ∃ x, packet Q x = z ∧ Separator.Test Q x

theorem accepts_iff (Q : ℕ) (x : Env (Item M t)) :
    accepts (packet Q x) ↔ Separator.Test Q x := by
  exact ⟨fun ⟨_,a,b⟩ => (same_packet a).mp b,fun h => ⟨x,rfl,h⟩⟩

theorem accepts_sound (e : Fin M ↪o Fin N) {z : Packet M t Q} {x : Env (Item N t)}
    (h : accepts z) (hx : expand e z = packet Q x) : Separator.Test Q x := by
  obtain ⟨y,rfl,ht⟩ := h
  rw [← packet_map] at hx
  exact (same_packet hx).mp ((test e Q _).mpr ht)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! Complete a cut report by arbitrary private fields. The centre cannot
detect which completion was used, provided the recorded history agrees. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function
variable {M N t Q : ℕ}

private theorem load_parts (hQ : Q ≤ M+1) (z : Fin (Q*(4*M)+M+1)) :
    ∃ d : Fin (4*M+1), ∃ v : Fin (M+1), Q*d.val + v.val = z.val := by
  have hz := z.isLt
  by_cases low : Q*(4*M) ≤ z.val
  · exact ⟨⟨4*M,Nat.lt_succ_self _⟩,⟨z.val-Q*(4*M),by omega⟩,Nat.add_sub_of_le low⟩
  have hpos : 0 < Q := Nat.pos_of_ne_zero fun h => by simp [h] at low
  refine ⟨⟨z.val/Q,?_⟩,⟨z.val%Q,(Nat.mod_lt _ hpos).trans_le hQ⟩,Nat.div_add_mod ..⟩
  exact Nat.lt_succ_of_lt ((Nat.div_lt_iff_lt_mul hpos).mpr ((lt_of_not_ge low).trans_eq (Nat.mul_comm Q (4*M))))

theorem history_exists (hQ : Q ≤ M+1) (z : History M t Q) :
    ∃ y : Item M t, history Q y = z := by
  choose d v ok using fun i => load_parts hQ (z.2 i)
  let a (i : Fin t) : Round.Header M := (z.1 i.succ,v i,d i,fun _ => z.1 i.castSucc)
  let c (i : Fin t) : Round.Label M := (a i,(z.1 0,0),fun _ => 0)
  refine ⟨(z.1 0,c),Prod.ext (funext ?_) (funext fun i => Fin.ext (ok i))⟩
  intro i
  cases i using Fin.cases <;> rfl

private theorem peer_complete (e : Fin M ↪o Fin N) (hQ : Q ≤ M+1)
    (x : Item M t) (y : Item N t × Port) (z : Peer M t Q)
    (h : Sum.map (onDart (entry e)) (raise e Q) z = peer Q (entry e x) y) :
    ∃ w, peer Q x w = z := by
  cases z with
  | inl w =>
    refine ⟨w,?_⟩
    rw [Sum.map_inl,peer] at h
    split at h
    · next same =>
      rw [← Sum.inl.inj h] at same
      change last (entry e w.1) = last (entry e x) at same
      simp only [last,before,e.injective.eq_iff] at same
      exact ite_eq_left same
    · contradiction
  | inr u =>
    obtain ⟨w,hw⟩ := history_exists hQ u
    refine ⟨(w,0),?_⟩
    rw [Sum.map_inr,peer] at h
    split at h
    · contradiction
    · next diff =>
      have eq : last (entry e w) = last y.1 :=
        congrFun (congrArg Prod.fst ((history_entry e Q w).trans
          ((congrArg (raise e Q) hw).trans (Sum.inr.inj h)))) (Fin.last t)
      rw [←eq] at diff
      simp only [last,before,e.injective.eq_iff] at diff
      exact (ite_eq_right diff).trans (congrArg Sum.inr hw)

theorem packet_complete (e : Fin M ↪o Fin N) (hQ : Q ≤ M+1)
    {z : Packet M t Q} {x : Env (Item N t)} (hx : expand e z = packet Q x) :
    ∃ y, packet Q y = z := by
  have self : entry e z.1 = x.self := (Prod.mk.inj hx).1
  choose r hr using fun i => peer_complete e hQ z.1 (x.nbr i) (z.2 i)
    (by rw [self]; exact congrFun (Prod.mk.inj hx).2 i)
  exact ⟨⟨z.1,r⟩, Prod.ext rfl (funext hr)⟩

/-- The projected report is sufficient to check any proposed environment.
No validity or injectivity assumptions on the original graph are needed. -/
theorem projected_iff (e : Fin M ↪o Fin N) (hQ : Q ≤ M+1)
    {z : Packet M t Q} {x : Env (Item N t)} (hx : expand e z = packet Q x) :
    accepts z ↔ Separator.Test Q x := by
  obtain ⟨y,rfl⟩ := packet_complete e hQ hx
  rw [←packet_map] at hx
  exact (accepts_iff Q y).trans ((test e Q y).symm.trans (same_packet hx))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! There is exactly one short packet for every vertex in a valid
separation. In the converse direction only the displayed packets are
needed to validate the global partition certificate. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function
variable {V : Type} [Fintype V] {M N t Q : ℕ} {G : Map V}
  {n : V → Fin N} {c : V → Label N t}
  {e : Fin M ↪o Fin N} {v : V}

def report (Q : ℕ) (G : Map V) (n : V → Fin N) (c : V → Label N t) (v : V) :=
  packet Q (G.env (fun w => (n w,c w)) v)

omit [Fintype V] in
theorem Dictionary.other {w : V} (hd : Dictionary e G n c v) (hw : part n c w = part n c v) :
    Dictionary e G n c w := by
  refine ⟨fun u hu => hd.own u (hu.trans hw), fun d hb hne => ?_⟩
  exact hd.cut d (hb.trans hw) (fun he => hne (he.trans hw.symm))

theorem Dictionary.report_range (hd : Dictionary e G n c v) (hn : Injective n)
    (h : Valid G n Q c) (hm : ∀ x, Nat.card {w // part n c w = part n c x} ≤ M) :
    report Q G n c v ∈ Set.range (expand e) := by
  obtain ⟨z,hz,_⟩ := hd.shorten hn h (hm v)
  have each (i : Port) :
      ∃ u : Peer M t Q, Sum.map (onDart (entry e)) (raise e Q) u = (report Q G n c v).2 i := by
    let d := (v,i)
    let w := (G.flip d).1
    change ∃ u, _ = peer Q (n v,c v) ((n w,c w),(G.flip d).2)
    by_cases same : part n c w = part n c v
    · obtain ⟨a,ha,_⟩ := (hd.other same).shorten hn h (hm w)
      refine ⟨.inl (a,(G.flip d).2),?_⟩
      change last (n w,c w) = last (n v,c v) at same
      rw [peer, ite_eq_left same, Sum.map_inl]
      exact congrArg Sum.inl (Prod.ext ha rfl)
    · obtain ⟨a,ha,_⟩ := hd.opposite hn h hm d rfl
      refine ⟨.inr a,?_⟩
      change last (n w,c w) ≠ last (n v,c v) at same
      rw [peer, ite_eq_right same, Sum.map_inr]
      exact congrArg Sum.inr ha
  choose u hu using each
  exact ⟨(z,u), Prod.ext hz (funext hu)⟩

theorem Dictionary.short_packet (hd : Dictionary e G n c v) (hn : Injective n)
    (h : Valid G n Q c) (hm : ∀ x, Nat.card {w // part n c w = part n c x} ≤ M)
    (hQ : Q ≤ M+1) :
    ∃! z : Packet M t Q, expand e z = report Q G n c v ∧ accepts z := by
  obtain ⟨z,hz⟩ := hd.report_range hn h hm
  exact ⟨z,⟨hz,(projected_iff e hQ hz).mpr (h v)⟩,
    fun y hy => expand_injective e (hy.1.trans hz.symm)⟩

omit [Fintype V] in
/-- Each vertex may use a different ordered dictionary. Neither
injectivity nor a component-size bound is needed for soundness. -/
theorem valid_of_packets (e : V → Fin M ↪o Fin N) (z : V → Packet M t Q)
    (ok : ∀ v, accepts (z v)) (he : ∀ v, expand (e v) (z v) = report Q G n c v) :
    Valid G n Q c := fun v => accepts_sound (e v) (ok v) (he v)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end
