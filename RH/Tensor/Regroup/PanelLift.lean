module
public import RH.Tensor.Regroup.Directions

/-! One group of original vertices may be represented either by one
configuration or by one singleton configuration per vertex. The latter
still remember every original port in their exceptional letters. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel.Witness
open Function
variable {α D V : Type} (M : ℕ) (dir : α → Port) (t : α → Option (Fin 1)) (E : Env α → Prop)

/-- All conditions on an original part, before testing its disk identity. -/
def Input (G : Map V) (f : V → α) : Prop :=
  ∃ k : Port, (∀ v, dir (f v) = k) ∧ G.Preconn ∧ (∃! v, t (f v) = some 0) ∧
    (∀ v, t (f v) ≠ none → G.flip (v,k) = (v,k)) ∧
    (∀ v, E (G.env f v)) ∧ Nat.card V ≤ M

def point : Map Unit := ⟨id,fun _ => rfl⟩

variable [Finite α] (wt : α → ℤ) (charge : α → D → ℤ) (cheap : ∀ a, |wt a| ≤ 1)

local notation "U" => table M dir t E wt charge cheap
local notation "read₀" => read M dir t E wt charge cheap

private theorem tab_unit (r : (U).R) :
    Multiset.tab (fun _ : Unit => r) = {r} := by simp [Multiset.tab_eq_sum]

theorem single_read (y : W M α) (r : (U).R) (eq : eval r = Sum.inr y)
    (hv : (U).Valid (fun _ => false) {r}) :
    accept M dir t E y ∧ point.Match (onPorts (U).sock (fun _ => r)) := by
  let c : (U).Cfg (fun _ => false) := ⟨{r},hv⟩
  obtain ⟨H,⟨hm,_,_,_,h⟩,_⟩ := Split.decode (M := M) dir t E (accept M dir t E)
    (wt ∘ project M) (charge ∘ project M) (fun a => cheap (project M a))
    _ c (fun _ : Unit => r) (tab_unit M dir t E wt charge cheap r)
  rcases h with ⟨k,f,hf,_⟩ | ⟨b,hb,hc,_,_,st⟩
  · exact (Sum.inr_ne_inl (eq.symm.trans (congrFun hf ()))).elim
  · have he : y = b := Sum.inr.inj (eq.symm.trans (congrFun hb ()))
    have p : H = point := Map.ext (funext st)
    exact ⟨he.symm ▸ hc,p ▸ hm⟩

theorem single_lift (y : W M α) (h : accept M dir t E y) (hs : 0 < M) :
    ∃! r : (U).R, eval r = Sum.inr y ∧ (U).Valid (fun _ => false) {r} := by
  have dec : Split.Decoded dir t E (accept M dir t E) point (fun _ => Sum.inr y) :=
    Or.inr ⟨y,rfl,h,inferInstance,inferInstance,fun _ => rfl⟩
  obtain ⟨r,⟨he,_,hv⟩,hu⟩ := Split.encode (M := M) dir t E (accept M dir t E)
    (wt ∘ project M) (charge ∘ project M) (fun a => cheap (project M a))
    point _ dec (by simpa using (show 1 ≤ M from hs))
  have eq : Multiset.tab r = {r ()} := tab_unit M dir t E wt charge cheap (r ())
  refine ⟨r (),⟨he (),eq ▸ hv⟩,?_⟩
  rintro q ⟨hq,hv⟩
  have hm := (single_read M dir t E wt charge cheap y q hq hv).2
  exact congrFun (hu (fun _ => q) ⟨fun _ => hq,hm,
    (tab_unit M dir t E wt charge cheap q).symm ▸ hv⟩) ()

variable [Finite V]

/-- The checks on the separate tables before recovering the original map. -/
def Checked (r : V → (U).R) : Prop :=
  ((∀ v, eval (r v) = Sum.inl (read₀ (r v))) ∧ (U).Valid (fun _ => false) (Multiset.tab r)) ∨
  (∃ y : V → W M α, (∀ v, eval (r v) = Sum.inr (y v)) ∧
    (∀ v, (U).Valid (fun _ => false) {r v}) ∧ Bal Env.sock (Multiset.tab y) ∧
    ((Multiset.tab y).map (t ∘ centre M)).count (some 0) ≤ 1)

/-- The two matched presentations refer to the same original vertices. -/
def Related (G : Map V) (f : V → α) (r : V → (U).R) : Prop :=
  (∀ v, read₀ (r v) = f v) ∧
  ((G.Disk [] ∧ (∀ v, eval (r v) = Sum.inl (f v)) ∧
      (U).Valid (fun _ => false) (Multiset.tab r) ∧
      ∃ k : Port, (∀ v, dir (f v) = k) ∧ (G.turn k).Match (onPorts (U).sock r)) ∨
   (¬ G.Disk [] ∧ ∃ y : V → W M α, (∀ v, eval (r v) = Sum.inr (y v)) ∧
      (∀ v, (U).Valid (fun _ => false) {r v}) ∧ G.Match (onPorts Env.sock y)))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel.Witness
end
end

/-! Each original part has exactly one representation. The disk identity
decides the branch. In the exceptional branch the original matching fixes
the failure certificate, then each vertex gets its own singleton panel. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel.Witness
open Function
variable {α D V : Type} [Finite α] [Finite V]
  (M : ℕ) (dir : α → Port) (t : α → Option (Fin 1)) (E : Env α → Prop)
  (wt : α → ℤ) (charge : α → D → ℤ) (cheap : ∀ a, |wt a| ≤ 1)
local notation "U" => table M dir t E wt charge cheap
local notation "read₀" => read M dir t E wt charge cheap

theorem lift (G : Map V) (f : V → α) (h : Input M dir t E G f) :
    ∃! r : V → (U).R, Related M dir t E wt charge cheap G f r := by
  obtain ⟨k,hk,hc,hr,hf,ok,hs⟩ := h
  obtain ⟨x,_⟩ := hr.exists
  by_cases good : G.Disk []
  · have piece : Split.Piece dir t E G f k := ⟨hk,hc,hr,hf,good,ok⟩
    obtain ⟨r,⟨he,hm,hv⟩,hu⟩ := Split.encode (M := M) dir t E (accept M dir t E)
      (wt ∘ project M) (charge ∘ project M) (fun a => cheap (project M a))
      _ _ (piece.decoded (accept M dir t E)) hs
    refine ⟨r,⟨fun v => congrArg (project M) (he v),Or.inl ⟨good,he,hv,k,hk,hm⟩⟩,?_⟩
    rintro q ⟨_,⟨_,ha,hv',j,hj,hm'⟩|⟨bad,_⟩⟩
    · obtain rfl : j = k := (hj x).symm.trans (hk x)
      exact hu q ⟨ha,hm',hv'⟩
    · exact (bad good).elim
  · obtain ⟨y,⟨hy,ha,hm⟩,hu⟩ := lift_bad M dir t E G f k hk hc hr hf good ok hs
    have hn : 0 < M := (Nat.card_pos_iff.mpr ⟨⟨x⟩,inferInstance⟩).trans_le hs
    have each (v) := single_lift M dir t E wt charge cheap (y v) (ha v) hn
    choose r hp using fun v => (each v).exists
    refine ⟨r,⟨fun v => (congrArg (project M) (hp v).1).trans (hy v),
      Or.inr ⟨good,y,fun v => (hp v).1,fun v => (hp v).2,hm⟩⟩,?_⟩
    rintro q ⟨hq,⟨d,_⟩|⟨_,z,hz,hv,hit⟩⟩
    · exact (good d).elim
    · have eq : z = y := hu z
        ⟨fun v => (congrArg (project M) (hz v)).symm.trans (hq v),
          fun v => (single_read M dir t E wt charge cheap _ _ (hz v) (hv v)).1,hit⟩
      subst z
      exact funext fun v => (each v).unique ⟨hz v,hv v⟩ (hp v)

theorem checked (G : Map V) (f : V → α) (h : Input M dir t E G f) (r : V → (U).R)
    (hr : Related M dir t E wt charge cheap G f r) :
    Checked M dir t E wt charge cheap r := by
  rcases hr with ⟨hr,⟨_,he,hv,_⟩|⟨_,y,he,hv,hm⟩⟩
  · exact Or.inl ⟨fun v => by rw [hr]; exact he v,hv⟩
  · refine Or.inr ⟨y,he,hv,bal_tab.mpr ⟨G,hm⟩,?_⟩
    obtain ⟨_,_,_,hu,_⟩ := h
    have eq : ∀ v, centre M (y v) = f v :=
      fun v => (congrArg (project M) (he v)).symm.trans (hr v)
    rw [Multiset.map_tab,Multiset.count_tab,Finite.card_le_one_iff_subsingleton]
    simp only [comp_apply,eq]
    exact ⟨fun a b => Subtype.ext (hu.unique a.property b.property)⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel.Witness
end
end

/-! A collection passing the table checks determines its original
wiring on any fixed enumeration. For exceptional parts, equality of
the directions along edges suffices. The tree marks force connectivity
before any global offset is chosen. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel.Witness
open Function
variable {α D V : Type} [Finite α] [Finite V]
  (M : ℕ) (dir : α → Port) (t : α → Option (Fin 1)) (E : Env α → Prop)
  (wt : α → ℤ) (charge : α → D → ℤ) (cheap : ∀ a, |wt a| ≤ 1)
local notation "U" => table M dir t E wt charge cheap
local notation "read₀" => read M dir t E wt charge cheap

theorem recover (r : V → (U).R) (hne : Nonempty V)
    (loc : ∀ e, E e → ∀ i, dir e.self = dir (e.nbr i).1)
    (h : Checked M dir t E wt charge cheap r) :
    ∃! G : Map V, Input M dir t E G (read₀ ∘ r) ∧
      Related M dir t E wt charge cheap G (read₀ ∘ r) r := by
  obtain ⟨x⟩ := hne
  rcases h with ⟨he,hv⟩|⟨y,he,hv,hb,hr⟩
  · let c : (U).Cfg (fun _ => false) := ⟨Multiset.tab r,hv⟩
    obtain ⟨H,⟨hm,hi,_,hs,dec⟩,_⟩ := Split.decode (M := M) dir t E (accept M dir t E)
      (wt ∘ project M) (charge ∘ project M) (fun a => cheap (project M a)) _ c r rfl
    rcases dec with ⟨k,f,hf,hp⟩|⟨y,hy,_⟩
    · have hf' : f = read₀ ∘ r :=
        funext fun v => Sum.inl.inj ((congrFun hf v).symm.trans (he v))
      subst f
      have turn : (H.turn (-k)).turn k = H := by
        simpa only [neg_neg] using H.turn_neg (-k)
      refine ⟨H.turn (-k),⟨⟨k,hp.direction,hp.conn,hp.root,hp.stub,hp.test,hs⟩,
        fun _ => rfl,Or.inl ⟨hp.disk,he,hv,k,hp.direction,by rw [turn]; exact hm⟩⟩,?_⟩
      rintro G ⟨_,_,⟨_,_,_,j,hj,hit⟩|⟨_,z,hz,_⟩⟩
      · obtain rfl : j = k := (hj x).symm.trans (hp.direction x)
        have e := hit.unique hm hi
        rw [← e,Map.turn_neg]
      · exact (Sum.inl_ne_inr ((he x).symm.trans (hz x))).elim
    · exact (Sum.inl_ne_inr ((he x).symm.trans (congrFun hy x))).elim
  · have ha (v) := (single_read M dir t E wt charge cheap _ _ (he v) (hv v)).1
    obtain ⟨k,hk⟩ := common_offset M dir t E y ha hb hr loc
    obtain ⟨G,⟨hm,hi,hs,hc,hroot,hf,bad,ok⟩,_⟩ :=
      recover_bad M dir t E y k hk ha ⟨x⟩ hb hr
    have eq : read₀ ∘ r = centre M ∘ y :=
      funext fun v => congrArg (project M) (he v)
    refine ⟨G,⟨?_,fun _ => rfl,Or.inr ⟨bad,y,he,hv,hm⟩⟩,?_⟩
    · rw [eq]
      exact ⟨k,hk,hc,hroot,hf,ok,hs⟩
    rintro H ⟨_,_,⟨_,hz,_⟩|⟨_,z,hz,_,hit⟩⟩
    · exact (Sum.inr_ne_inl ((he x).symm.trans (hz x))).elim
    · have ez : z = y := funext fun v => Sum.inr.inj ((hz v).symm.trans (he v))
      subst z
      exact hit.unique hm hi

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinPanel.Witness
end
end
