module
public import RH.Tensor.Separation.SoupCalculus
public import Mathlib.Data.Finset.Sort

/-!
Each request names a key, its table size, a rank and a public site.
A representative for this rank also carries the site at the preceding
rank. Rank zero points to the last rank. Only the other links compare
sites. A missing last rank therefore breaks the same check as any gap.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
open scoped Classical

abbrev Pos (B : ℕ) := Fin (B+1)
abbrev Claim (K P : Type) (B : ℕ) := K × Pos B × Pos B × P
abbrev Grant (K P : Type) (B : ℕ) := Claim K P B × P

variable {K P : Type} {B H : ℕ}

def slot (c : Claim K P B) : K × Pos B := (c.1,c.2.2.1)

def prev (k i : Pos B) : Pos B :=
  ⟨(if i.val = 0 then k.val else i.val) - 1, by split <;> omega⟩

def need (g : Grant K P B) : Claim K P B :=
  (g.1.1,g.1.2.1,prev g.1.2.1 g.1.2.2.1,g.2)

variable [LinearOrder P]

def Allowed (g : Grant K P B) : Prop :=
  g.1.2.2.1 < g.1.2.1 ∧ (0 < g.1.2.2.1.val → g.2 < g.1.2.2.2)

/-- The desired specification on the original requests, including repeats. -/
structure Valid (m : Multiset (Claim K P B)) : Prop where
  range : ∀ {a k i p}, (a,k,i,p) ∈ m → i < k
  same : ∀ {x y}, x ∈ m → y ∈ m → slot x = slot y → x = y
  size : ∀ {a k i p l j q}, (a,k,i,p) ∈ m → (a,l,j,q) ∈ m → k = l
  full : ∀ {a k i p}, (a,k,i,p) ∈ m → ∀ j < k, ∃ q, (a,k,j,q) ∈ m
  order : ∀ {a k i p l j q}, (a,k,i,p) ∈ m → (a,l,j,q) ∈ m → i < j → p < q

/-- The first test is local to a representative, the others are additive. -/
structure Checked (H : ℕ) (m : Multiset (Claim K P B)) (r : Multiset (Grant K P B)) : Prop where
  allowed : ∀ g ∈ r, Allowed g
  once : ((r.map Prod.fst).map slot).Nodup
  used : r.map Prod.fst ≤ m
  cover : ∀ c, m.count c ≤ H * (r.map Prod.fst).count c
  links : ∀ c, (r.map need).count c ≤ H * (r.map Prod.fst).count c

variable {m : Multiset (Claim K P B)} {r : Multiset (Grant K P B)}

private theorem reach {α : Type} [DecidableEq α] {x y : Multiset α}
    (h : ∀ c, x.count c ≤ H * y.count c) : x ⊆ y := by
  intro c hc
  by_contra hy
  have := (Multiset.count_pos.mpr hc).trans_le (h c)
  simp [Multiset.count_eq_zero_of_notMem hy] at this

private theorem cover_of_small {α : Type} [DecidableEq α] {x y : Multiset α}
    (hx : x.card ≤ H) (h : x ⊆ y) (c : α) : x.count c ≤ H * y.count c := by
  by_cases hc : c ∈ x
  · exact ((Multiset.count_le_card _ _).trans hx).trans
      (Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr (h hc)))
  · rw [Multiset.count_eq_zero_of_notMem hc]
    exact Nat.zero_le _

theorem Checked.granted (h : Checked H m r) : r.map Prod.fst = m.dedup := by
  apply (Multiset.Nodup.ext (Multiset.Nodup.of_map slot h.once) (Multiset.nodup_dedup m)).mpr
  intro a
  rw [Multiset.mem_dedup]
  exact ⟨fun hx => Multiset.subset_of_le h.used hx, fun hx => reach h.cover hx⟩

theorem Checked.small (h : Checked H m r) : r.card ≤ m.card := by
  simpa only [Multiset.card_map] using Multiset.card_le_card h.used

theorem Checked.same (h : Checked H m r) {x y} (hx : x ∈ m) (hy : y ∈ m)
    (eq : slot x = slot y) : x = y :=
  Multiset.inj_on_of_nodup_map h.once _ (reach h.cover hx) _ (reach h.cover hy) eq

theorem Checked.needed (h : Checked H m r) {g} (hg : g ∈ r) : need g ∈ m :=
  Multiset.subset_of_le h.used (reach h.links (Multiset.mem_map.mpr ⟨g,hg,rfl⟩))

theorem Checked.step (h : Checked H m r) {a k i p} (hc : (a,k,i,p) ∈ m) :
    i < k ∧ ∃ q, (a,k,prev k i,q) ∈ m ∧ (0 < i.val → q < p) := by
  obtain ⟨⟨c,q⟩, hg, e⟩ := Multiset.mem_map.mp (reach h.cover hc)
  change c = (a,k,i,p) at e
  subst c
  exact ⟨(h.allowed _ hg).1,q,h.needed hg,(h.allowed _ hg).2⟩

/-- Every initial segment of a reported rank is present. -/
theorem Checked.down (h : Checked H m r) {a k i p} (hc : (a,k,i,p) ∈ m)
    (j : Pos B) (hj : j ≤ i) : ∃ q, (a,k,j,q) ∈ m ∧ q ≤ p := by
  suffices ∀ n : ℕ, ∀ (t : Pos B) (x : P), t.val = n →
      (a,k,t,x) ∈ m → j ≤ t → ∃ q, (a,k,j,q) ∈ m ∧ q ≤ x from
    this _ _ _ rfl hc hj
  intro n
  induction n with
  | zero =>
    intro t x he ht hl
    have : j = t := Fin.ext (by change j.val ≤ t.val at hl; omega)
    exact ⟨x,this.symm ▸ ht,le_rfl⟩
  | succ n ih =>
    intro t x he ht hl
    by_cases e : j = t
    · exact ⟨x,e.symm ▸ ht,le_rfl⟩
    obtain ⟨_,q,hq,lt⟩ := h.step ht
    have val : (prev k t).val = n := by simp [prev,he]
    have hjt : j.val < t.val := lt_of_le_of_ne hl (fun heq => e (Fin.ext heq))
    obtain ⟨y,hy,le⟩ := ih _ q val hq (by change j.val ≤ (prev k t).val; omega)
    exact ⟨y,hy,le.trans (lt (by omega)).le⟩

theorem Checked.valid (h : Checked H m r) : Valid m where
  range hc := (h.step hc).1
  same := fun hx hy eq => h.same hx hy eq
  size := by
    intro a k i p l j q hc hd
    obtain ⟨x,hx,_⟩ := h.down hc 0 (Fin.zero_le _)
    obtain ⟨y,hy,_⟩ := h.down hd 0 (Fin.zero_le _)
    exact congrArg (fun c : Claim K P B => c.2.1) (h.same hx hy rfl)
  full := by
    intro a k i p hc j hj
    obtain ⟨x,hx,_⟩ := h.down hc 0 (Fin.zero_le _)
    obtain ⟨_,y,hy,_⟩ := h.step hx
    have v : (prev k 0).val = k.val - 1 := by simp [prev]
    change j.val < k.val at hj
    obtain ⟨z,hz,_⟩ := h.down hy j (by change j.val ≤ (prev k 0).val; omega)
    exact ⟨z,hz⟩
  order := by
    intro a k i p l j q hc hd hij
    obtain ⟨_,x,hx,hlt⟩ := h.step hd
    change i.val < j.val at hij
    have v : (prev l j).val = j.val - 1 := by
      simp only [prev, ite_eq_right (show j.val ≠ 0 by omega)]
    obtain ⟨y,hy,hle⟩ := h.down hx i (by change i.val ≤ (prev l j).val; omega)
    have e : p = y := congrArg (fun c : Claim K P B => c.2.2.2) (h.same hc hy rfl)
    exact e.trans_le hle |>.trans_lt (hlt (by omega))

private theorem prev_lt {k i : Pos B} (hi : i < k) : prev k i < k := by
  change i.val < k.val at hi
  change (prev k i).val < k.val
  simp only [prev]
  split <;> omega

theorem Valid.issue (h : Valid m) (cap : m.card ≤ H) : ∃ r, Checked H m r := by
  have step (c : Claim K P B) (hc : c ∈ m) : ∃ q, need (c,q) ∈ m :=
    h.full hc _ (prev_lt (h.range hc))
  let add (c : Claim K P B) : Grant K P B :=
    (c,if hc : c ∈ m then (step c hc).choose else c.2.2.2)
  have req (c) (hc : c ∈ m) : need (add c) ∈ m := by
    simpa only [add,dite_eq_left hc] using (step c hc).choose_spec
  let r := m.dedup.map add
  have eq : r.map Prod.fst = m.dedup := by
    rw [Multiset.map_map]
    exact Multiset.map_id' _
  refine ⟨r,?_,?_,eq.symm ▸ Multiset.dedup_le m,?_,?_⟩
  · intro g hg
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hg
    have hm := Multiset.mem_dedup.mp hc
    refine ⟨h.range hm,fun hi => h.order (req c hm) hm ?_⟩
    change prev c.2.1 c.2.2.1 < c.2.2.1
    change 0 < c.2.2.1.val at hi
    change (prev c.2.1 c.2.2.1).val < c.2.2.1.val
    simp only [prev,ite_eq_right hi.ne']
    omega
  · rw [eq]
    exact Multiset.Nodup.map_on (fun _ hx _ hy =>
      h.same (Multiset.mem_dedup.mp hx) (Multiset.mem_dedup.mp hy)) (Multiset.nodup_dedup _)
  · rw [eq]
    exact cover_of_small cap (Multiset.subset_dedup _)
  · apply cover_of_small
    · rw [Multiset.card_map,← Multiset.card_map (f := Prod.fst),eq]
      exact (Multiset.card_le_card (Multiset.dedup_le _)).trans cap
    · intro c hc
      obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hc
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hg
      rw [eq,Multiset.mem_dedup]
      exact req _ (Multiset.mem_dedup.mp hx)

theorem Checked.unique {r' : Multiset (Grant K P B)} (h : Checked H m r)
    (h' : Checked H m r') : r = r' := by
  have sub {u v : Multiset (Grant K P B)} (a : Checked H m u) (b : Checked H m v) :
      u ⊆ v := by
    rintro ⟨c,p⟩ hg
    have hc : c ∈ v.map Prod.fst := by
      rw [b.granted,← a.granted]
      exact Multiset.mem_map.mpr ⟨_,hg,rfl⟩
    obtain ⟨⟨x,q⟩,hx,e⟩ := Multiset.mem_map.mp hc
    change x = c at e
    subst x
    have he : p = q := congrArg (fun z : Claim K P B => z.2.2.2)
      (a.same (a.needed hg) (b.needed hx) rfl)
    exact he.symm ▸ hx
  apply (Multiset.Nodup.ext (Multiset.Nodup.of_map _ (Multiset.Nodup.of_map _ h.once))
    (Multiset.Nodup.of_map _ (Multiset.Nodup.of_map _ h'.once))).mpr
  exact fun _ => ⟨fun hg => sub h h' hg, fun hg => sub h' h hg⟩

/-- Repeated occurrences determine a single increasing translation at a key. -/
theorem Valid.translation (h : Valid m) {a k i p} (hc : (a,k,i,p) ∈ m) :
    ∃! t : Fin k.val → P, StrictMono t ∧
      ∀ j : Fin k.val, (a,k,j.castLE k.isLt.le,t j) ∈ m := by
  choose f hf using fun j : Fin k.val => h.full hc (j.castLE k.isLt.le) j.isLt
  refine ⟨f, ⟨fun x y he => h.order (hf x) (hf y) he,hf⟩,?_⟩
  intro g hg
  funext j
  exact congrArg (fun c : Claim K P B => c.2.2.2) (h.same (hg.2 j) (hf j) rfl)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
end
end

/-! Sparse charges for registering sites. The coordinate for a key and rank
has threshold one. The other coordinates count claims, comparing the two
multisets in both directions and checking the previous site of every grant. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
open scoped Classical
open Codec

variable {K P : Type} {B H : ℕ}

abbrev Coord (K P : Type) (B : ℕ) :=
  (K × Pos B) ⊕ Claim K P B ⊕ Claim K P B ⊕ Claim K P B

def limit : Coord K P B → Bool := Sum.elim (fun _ => true) (fun _ => false)

def ticket (c : Claim K P B) : Coord K P B → ℤ :=
  Sum.elim 0 (Sum.elim (postAt c (-1)) (Sum.elim (postAt c 1) 0))

def reserve (H : ℕ) (g : Grant K P B) : Coord K P B → ℤ :=
  Sum.elim (postAt (slot g.1) 1) (Sum.elim (postAt g.1 1)
    (Sum.elim (postAt g.1 (-H)) (postAt (need g) 1 + postAt g.1 (-H))))

def Pay (H : ℕ) (m : Multiset (Claim K P B)) (r : Multiset (Grant K P B)) : Prop :=
  ∀ d, (m.map ticket).sum d + (r.map (reserve H)).sum d ≤ (limit d).toNat

section
variable [LinearOrder P]

theorem sum_ticket (m : Multiset (Claim K P B)) :
    (m.map ticket).sum = Sum.elim (0 : K × Pos B → ℤ) (Sum.elim (fun c => -(m.count c : ℤ))
      (Sum.elim (fun c => (m.count c : ℤ)) (0 : Claim K P B → ℤ))) := by
  induction m using Multiset.induction_on with
  | empty => funext d; rcases d with _|_|_|_ <;> simp
  | cons x m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    funext d
    rcases d with a|a|a|a <;> simp [ticket,postAt_apply,Multiset.count_cons]
      <;> split_ifs <;> omega

theorem sum_reserve (r : Multiset (Grant K P B)) :
    (r.map (reserve H)).sum = Sum.elim
      (fun x => (((r.map Prod.fst).map slot).count x : ℤ))
      (Sum.elim (fun c => ((r.map Prod.fst).count c : ℤ))
        (Sum.elim (fun c => -(H:ℤ) * (r.map Prod.fst).count c)
          (fun c => ((r.map need).count c : ℤ) + -(H:ℤ) * (r.map Prod.fst).count c))) := by
  induction r using Multiset.induction_on with
  | empty => funext d; rcases d with _|_|_|_ <;> simp
  | cons x r ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    funext d
    rcases d with a|a|a|a <;>
      simp only [reserve,Pi.add_apply,Sum.elim_inl,Sum.elim_inr,postAt_apply,
        Multiset.map_cons,Multiset.count_cons,Nat.cast_add,mul_add]
      <;> split_ifs <;> simp <;> omega

variable {m : Multiset (Claim K P B)} {r : Multiset (Grant K P B)}

theorem checked_iff : Checked H m r ↔ (∀ g ∈ r, Allowed g) ∧ Pay H m r := by
  have row (x y : ℕ) : (x : ℤ) + -(H:ℤ) * y ≤ 0 ↔ x ≤ H * y := by
    rw [neg_mul,← Int.ofNat_le,Int.natCast_mul]
    omega
  simp only [Pay,sum_ticket,sum_reserve,limit,Sum.forall,Sum.elim_inl,Sum.elim_inr,
    Pi.zero_apply,zero_add,Bool.toNat_false,Bool.toNat_true,Nat.cast_zero,Nat.cast_one,row]
  rw [show (∀ d, ((Multiset.map slot (Multiset.map Prod.fst r)).count d : ℤ) ≤ 1) ↔
      (Multiset.map slot (Multiset.map Prod.fst r)).Nodup by
        rw [Multiset.nodup_iff_count_le_one]; simp]
  constructor
  · intro h
    refine ⟨h.allowed,h.once,?_,h.cover,h.links⟩
    intro c
    have := Multiset.count_le_of_le c h.used
    omega
  · rintro ⟨ok,one,used,cover,links⟩
    refine ⟨ok,one,Multiset.le_iff_count.mpr ?_,cover,links⟩
    intro c
    specialize used c
    omega

end

/-- The four families of coordinates, with a codec for each kind of label. -/
abbrev columns (a : Codec (K × Pos B)) (c : Codec (Claim K P B)) : Codec (Coord K P B) :=
  a.sum (c.sum (c.sum c))

variable {σ : Type} {S : Signals σ} {w k : ℕ} {a : Codec (K × Pos B)}
  {c : Codec (Claim K P B)}

theorem ticket_emits {f : σ → Claim K P B} (hf : c.Easy w S k f) (hk : 1 ≤ k) :
    (columns a c).Emits w S (k+k) (fun x => ticket (f x)) := by
  have neg := Emits.single hf (Digits.const (-1)) (fun _ => Nat.one_le_two_pow) hk
  have pos := Emits.single hf (Digits.const 1) (fun _ => Nat.one_le_two_pow) hk
  exact (neg.sumElim (pos.inl c)).inr a

theorem reserve_emits {f : σ → Grant K P B}
    (hs : a.Easy w S k (fun x => slot (f x).1))
    (hc : c.Easy w S k (fun x => (f x).1))
    (hn : c.Easy w S k (fun x => need (f x)))
    (hk : 1 ≤ k) (hH : H ≤ 2^k) :
    (columns a c).Emits w S (k+(k+(k+(k+k)))) (fun x => reserve H (f x)) := by
  have one := Emits.single hs (Digits.const 1) (fun _ => Nat.one_le_two_pow) hk
  have give := Emits.single hc (Digits.const 1) (fun _ => Nat.one_le_two_pow) hk
  have prev := Emits.single hn (Digits.const 1) (fun _ => Nat.one_le_two_pow) hk
  have pay := Emits.single hc (Digits.const (-(H:ℤ))) (fun _ => by simpa using hH) hk
  exact one.sumElim (give.sumElim (pay.sumElim (prev.add pay)))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
end
end

/-! Project the set of stations and their local ranks from checked claims.
A representative contributes its station exactly once, even when many
displayed claims have the same station. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
open scoped Classical

variable {K P : Type} {B H : ℕ}

def sites (m : Multiset (Claim K P B)) (a : K) : Finset P :=
  ((m.filter (fun c => c.1 = a)).map (fun c => c.2.2.2)).toFinset

variable {m : Multiset (Claim K P B)} {r : Multiset (Grant K P B)}
  {a : K} {k i : Pos B} {p : P}

theorem mem_sites : p ∈ sites m a ↔ ∃ k i, (a,k,i,p) ∈ m := by
  rw [sites,Multiset.mem_toFinset,Multiset.mem_map]
  constructor
  · rintro ⟨⟨b,l,j,q⟩,hc,e⟩
    obtain ⟨hm,hb⟩ := Multiset.mem_filter.mp hc
    change b = a at hb
    change q = p at e
    subst b q
    exact ⟨_,_,hm⟩
  · rintro ⟨l,j,hm⟩
    exact ⟨_,Multiset.mem_filter.mpr ⟨hm,rfl⟩,rfl⟩

variable [LinearOrder P]

theorem Valid.card_sites (h : Valid m) (hc : (a,k,i,p) ∈ m) :
    (sites m a).card = k.val := by
  obtain ⟨f,⟨mono,mem⟩,_⟩ := h.translation hc
  have eq : sites m a = Finset.univ.image f := by
    ext q
    rw [mem_sites,Finset.mem_image]
    constructor
    · rintro ⟨l,j,hj⟩
      have e := h.size hc hj
      subst l
      let u : Fin k.val := ⟨j.val,h.range hj⟩
      exact ⟨u, Finset.mem_univ _, congrArg (fun c : Claim K P B => c.2.2.2)
        (h.same (mem u) hj rfl)⟩
    · rintro ⟨u,_,rfl⟩
      exact ⟨_,_,mem u⟩
  rw [eq,Finset.card_image_of_injective _ mono.injective,Finset.card_univ,Fintype.card_fin]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
end
end

/-! A canonical rank depends only on the set of stations at a key.
It is independent of the multiplicity and order of its requests. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
open scoped Classical

variable {K P : Type} [LinearOrder P] {B : ℕ}
  {m : Multiset (Claim K P B)} {a : K} {k i : Pos B} {p : P} {S : Finset P}

def number (B : ℕ) (S : Finset P) (p : P) : Pos B :=
  if h : p ∈ S ∧ S.card ≤ B then
    ((S.orderIsoOfFin rfl).symm ⟨p,h.1⟩).castLE (Nat.le_succ_of_le h.2)
  else 0

def Named (A : K → Finset P) (c : Claim K P B) : Prop :=
  c.2.1.val = (A c.1).card ∧ c.2.2.1 = number B (A c.1) c.2.2.2

theorem number_at (hk : S.card = k.val) (hp : p ∈ S) :
    number B S p = ((S.orderIsoOfFin hk).symm ⟨p,hp⟩).castLE k.isLt.le := by
  have hs := hk.trans_le (Nat.le_of_lt_succ k.isLt)
  rw [number,dite_eq_left (And.intro hp hs)]
  exact Fin.ext ((S.orderIsoOfFin_symm_apply rfl ⟨p,hp⟩).trans
    (S.orderIsoOfFin_symm_apply hk ⟨p,hp⟩).symm)

theorem number_mono (hs : S.card ≤ B) : StrictMonoOn (number B S) (↑S : Set P) := by
  intro p hp q hq hpq
  change p ∈ S at hp
  change q ∈ S at hq
  rw [number,dite_eq_left (And.intro hp hs),number,dite_eq_left (And.intro hq hs)]
  exact (S.orderIsoOfFin rfl).symm.strictMono
    (show (⟨p,hp⟩ : S) < ⟨q,hq⟩ from hpq)

theorem number_full (hk : S.card = k.val) (hi : i < k) :
    ∃ p ∈ S, number B S p = i := by
  let j : Fin k.val := ⟨i.val,hi⟩
  let f := S.orderIsoOfFin hk
  refine ⟨(f j).val,(f j).property,?_⟩
  rw [number_at hk (f j).property]
  change (f.symm (f j)).castLE k.isLt.le = _
  rw [f.symm_apply_apply]
  rfl

theorem Valid.named (h : Valid m) {c} (hc : c ∈ m) : Named (sites m) c := by
  rcases c with ⟨a,k,i,p⟩
  let S := sites m a
  have hs := h.card_sites hc
  refine ⟨hs.symm,?_⟩
  change i = number B S p
  have hp : p ∈ S := mem_sites.mpr ⟨_,_,hc⟩
  obtain ⟨f,⟨mono,mem⟩,_⟩ := h.translation hc
  have eq := Finset.orderEmbOfFin_unique hs
    (fun j => mem_sites.mpr ⟨_,_,mem j⟩) mono
  let j : Fin k.val := ⟨i.val,h.range hc⟩
  have he : S.orderIsoOfFin hs j = (⟨p,hp⟩ : S) := by
    apply Subtype.ext
    change S.orderEmbOfFin hs j = p
    rw [← eq]
    exact congrArg (fun c : Claim K P B => c.2.2.2) (h.same (mem j) hc rfl)
  rw [number_at hs hp,← he,OrderIso.symm_apply_apply]
  rfl

theorem valid_of_named (h : ∀ c ∈ m, Named (sites m) c) : Valid m := by
  have size {a k i p} (hc : (a,k,i,p) ∈ m) : (sites m a).card = k.val := (h _ hc).1.symm
  have eq {a k i p} (hc : (a,k,i,p) ∈ m) : i = number B (sites m a) p := (h _ hc).2
  have bound {a k i p} (hc : (a,k,i,p) ∈ m) : (sites m a).card ≤ B :=
    (size hc).trans_le (Nat.le_of_lt_succ k.isLt)
  have mem {a k i p} (hc : (a,k,i,p) ∈ m) : p ∈ sites m a := mem_sites.mpr ⟨_,_,hc⟩
  constructor
  · intro a k i p hc
    rw [eq hc,number_at (size hc) (mem hc)]
    exact ((sites m a).orderIsoOfFin (size hc) |>.symm ⟨p,mem hc⟩).isLt
  · rintro ⟨a,k,i,p⟩ ⟨b,l,j,q⟩ hx hy e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,i) = (b,j) from e)
    have hl : k = l := Fin.ext ((size hx).symm.trans (size hy))
    have hp : p = q := (number_mono (bound hx)).injOn (mem hx) (mem hy)
      ((eq hx).symm.trans (eq hy))
    rw [hp,hl]
  · intro a k i p l j q hx hy
    exact Fin.ext ((size hx).symm.trans (size hy))
  · intro a k i p hc j hj
    obtain ⟨q,hq,e⟩ := number_full (size hc) hj
    obtain ⟨l,t,ht⟩ := mem_sites.mp hq
    have hl : l = k := Fin.ext ((size ht).symm.trans (size hc))
    exact ⟨q,by rwa [hl,(eq ht).trans e] at ht⟩
  · intro a k i p l j q hx hy hlt
    rw [eq hx,eq hy] at hlt
    exact (number_mono (bound hx)).lt_iff_lt (mem hx) (mem hy) |>.mp hlt

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
end
end
