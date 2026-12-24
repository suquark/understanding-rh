module
public import RH.Tensor.Regroup.Names
public import RH.Tensor.Regroup.Requests
public import RH.Tensor.Simulation.RingNames
import RH.Tactics.Diagonal

/-! Translate the canonical ranks of public reports into full names.
Only the site part is translated. The number within the site is retained. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Grammar.Mark PublicLabels
local instance {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
local instance {s : Scale} : LE (RingHost.Site s) := (RingHost.siteOrder s).toLE

variable (s : Scale) {m B : ℕ}

def siteOrder : RingHost.Site s ≃o Fin (s.N*s.L) :=
  ⟨RingHost.siteNumber s,Iff.rfl⟩

def pack (m : ℕ) (p : RingHost.Site s) (a : Fin B) : Fin ((s.N*s.L+(m+1))*B) :=
  finProdFinEquiv ((siteOrder s p).castAdd (m+1),a)

def readSite (z : Fin ((s.N*s.L+(m+1))*B)) : RingHost.Site s :=
  let i := (finProdFinEquiv.symm z).1
  if h : i.val < (s.N*s.L) then (siteOrder s).symm ⟨i.val,h⟩ else (fun _ => false,RingHost.first s)

@[simp] theorem readSite_pack (p : RingHost.Site s) (a : Fin B) :
    readSite s (pack s m p a) = p := by
  unfold readSite pack
  rw [Equiv.symm_apply_apply]
  exact (dite_eq_left (siteOrder s p).isLt).trans ((siteOrder s).symm_apply_apply p)

def padSites (S : Finset (RingHost.Site s)) (hs : S.card ≤ m) : Fin (m+1) ↪o Fin (s.N*s.L+(m+1)) :=
  padOrder ((S.orderEmbOfFin rfl).trans (siteOrder s).toOrderEmbedding)
    (Nat.le_succ_of_le hs)

def table (B : ℕ) (S : Finset (RingHost.Site s)) (hs : S.card ≤ m) :
    Fin ((m+1)*B) ↪o Fin ((s.N*s.L+(m+1))*B) := liftName B (padSites s S hs)

theorem number_lookup (S : Finset (RingHost.Site s)) (hs : S.card ≤ m) {p : RingHost.Site s} (hp : p ∈ S) :
    padSites s S hs (number m S p) = (siteOrder s p).castAdd (m+1) := by
  rw [padSites,number,dite_eq_left (And.intro hp hs),padOrder_front]
  apply congrArg (Fin.castAdd _)
  apply (siteOrder s).injective.eq_iff.mpr
  exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨p,hp⟩)

theorem table_lookup (S : Finset (RingHost.Site s)) (hs : S.card ≤ m)
    {p : RingHost.Site s} (hp : p ∈ S) (a : Fin B) :
    table s B S hs (finProdFinEquiv (number m S p,a)) = pack s m p a := by
  rw [table,liftName_pair,number_lookup s S hs hp]; rfl

theorem table_range (S : Finset (RingHost.Site s)) (hs : S.card ≤ m) (p : RingHost.Site s) (a : Fin B) :
    pack s m p a ∈ Set.range (table s B S hs) ↔ p ∈ S := by
  constructor
  · rw [pack,table,in_range_pair,padSites,padOrder_range]
    rintro ⟨j,hj⟩
    have e : S.orderEmbOfFin rfl j = p := (siteOrder s).injective hj
    exact e ▸ S.orderEmbOfFin_mem rfl j
  · exact fun hp => ⟨_,table_lookup s S hs hp a⟩

theorem table_iff (S : Finset (RingHost.Site s)) (hs : S.card ≤ m) {p : RingHost.Site s} {a : Fin B}
    {i : Fin ((m+1)*B)} :
    table s B S hs i = pack s m p a ↔
      p ∈ S ∧ i = finProdFinEquiv (number m S p,a) := by
  constructor
  · intro he
    have hp := (table_range s S hs p a).mp ⟨i,he⟩
    exact ⟨hp,(table s B S hs).injective (he.trans (table_lookup s S hs hp a).symm)⟩
  · rintro ⟨hp,rfl⟩
    exact table_lookup s S hs hp a

theorem request_lookup {K : Type} (r : Multiset (Req K (RingHost.Site s) m))
    (h : Honest (RingHost.near s) r) (u : Claim K (RingHost.Site s) m) (hu : u ∈ r.map basic)
    (hs : (scope (RingHost.near s) r u.1).card ≤ m) (a : Fin B) :
    table s B (scope (RingHost.near s) r u.1) hs (finProdFinEquiv (u.2.2.1,a)) = pack s m u.2.2.2 a := by
  rw [(h.names u hu).2]
  exact table_lookup s _ hs (mem_sites.mpr ⟨u.2.1,u.2.2.1,Multiset.mem_add.mpr (.inl hu)⟩) a

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! The public list at a block includes all local sites and the three
neighbours of each site. Only the far history is needed at a cut.
A dart internal to the block needs no public history. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function Grammar.Mark
open scoped Classical

variable {s : Scale} {V K : Type} [Fintype V] {t m B : ℕ}
abbrev Slot (t : ℕ) := Option RingHost.Dir ⊕ (Port × Fin (t+1))

def requestAt (G : Map V) (key : V → K) (site : V → RingHost.Site s)
    (trace : V → Fin (t+1) → RingHost.Site s) (v : V) : Slot t → RingHost.Site s
  | .inl none => site v
  | .inl (some j) => RingHost.near s (site v) j
  | .inr (i,j) =>
    let w := (G.flip (v,i)).1
    if key w = key v then site v else trace w j

def regionSites (G : Map V) (key : V → K) (site : V → RingHost.Site s)
    (trace : V → Fin (t+1) → RingHost.Site s) (a : K) : Finset (RingHost.Site s) :=
  Finset.univ.image (fun p : {v // key v = a} × Slot t =>
    requestAt G key site trace p.1 p.2)

variable (G : Map V) (key : V → K) (site : V → RingHost.Site s)
    (trace : V → Fin (t+1) → RingHost.Site s) (a : K)

theorem sites_card :
    (regionSites G key site trace a).card ≤
      Nat.card {v // key v = a} * (4+4*(t+1)) := by
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_univ,←Nat.card_eq_fintype_card,Nat.card_prod]
  refine Nat.mul_le_mul_left _ ?_
  simp [Slot,Nat.card_eq_fintype_card,Port,RingHost.Dir]

def atCut (p : RingHost.Site s) :=
  ∃ v, key v = a ∧ ∃ i, key (G.flip (v,i)).1 ≠ key v ∧
    ∃ j, trace (G.flip (v,i)).1 j = p

theorem mem_regionSites (p : RingHost.Site s) : p ∈ regionSites G key site trace a ↔
    (∃ v, key v = a ∧ site v = p) ∨
    (∃ v, key v = a ∧ ∃ j, RingHost.near s (site v) j = p) ∨
    atCut G key trace a p := by
  rw [regionSites,Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨v,hv⟩,i⟩,_,rfl⟩
    rcases i with (_|j)|⟨i,j⟩
    · exact .inl ⟨v,hv,rfl⟩
    · exact .inr (.inl ⟨v,hv,j,rfl⟩)
    · by_cases eq : key (G.flip (v,i)).1 = key v
      · exact .inl ⟨v,hv,by simp [requestAt,eq]⟩
      · refine .inr (.inr ⟨v,hv,i,eq,j,?_⟩)
        simp [requestAt,eq]
  · rintro (⟨v,hv,rfl⟩|⟨v,hv,j,rfl⟩|⟨v,hv,i,diff,j,hj⟩)
    · exact ⟨(⟨v,hv⟩,.inl none),Finset.mem_univ _,rfl⟩
    · exact ⟨(⟨v,hv⟩,.inl (some j)),Finset.mem_univ _,rfl⟩
    · exact ⟨(⟨v,hv⟩,.inr (i,j)),Finset.mem_univ _,by simp [requestAt,diff,hj]⟩

theorem scope_eq (r : Multiset (PublicLabels.Req K (RingHost.Site s) m))
    (basic : ∀ p, (∃ k i, (a,k,i,p) ∈ r.map PublicLabels.basic) ↔
      (∃ v, key v = a ∧ site v = p) ∨ atCut G key trace a p)
    (active : ∀ p, (∃ u ∈ PublicLabels.requests r, u.1.1 = a ∧ u.1.2.2.2 = p) ↔
      ∃ v, key v = a ∧ site v = p) :
    PublicLabels.scope (RingHost.near s) r a = regionSites G key site trace a := by
  ext p
  rw [PublicLabels.mem_scope,mem_regionSites,basic]
  constructor
  · rintro (h | ⟨u,hu,e,j,rfl⟩)
    · exact h.imp_right Or.inr
    obtain ⟨v,hv,eq⟩ := (active _).mp ⟨u,hu,e,rfl⟩
    exact .inr (.inl ⟨v,hv,j,by rw [eq]⟩)
  · rintro (h|⟨v,hv,j,rfl⟩|h)
    · exact .inl (.inl h)
    · obtain ⟨u,hu,e,eq⟩ := (active _).mpr ⟨v,hv,rfl⟩
      exact .inr ⟨u,hu,e,j,by rw [eq]⟩
    · exact .inl (.inr h)

set_option exponentiation.threshold 5000 in
theorem region_small (h : Nat.card {v // key v = a} ≤ s.mesoSize) (ht : t ≤ s.B 5) :
    (regionSites G key site trace a).card ≤ s.B (10^951) :=
  (sites_card G key site trace a).trans (by diag_bound s [h,ht])

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! Specialize the packet to the same block names, processor names and
padded alphabet as the public register. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function Grammar.Mark
variable {s : Scale} {V : Type} [Fintype V] {m B t Q : ℕ}
abbrev Space (s : Scale) (m B : ℕ) := Fin ((s.N*s.L+(m+1))*B)

def traceOf (s : Scale) (n : V → Space s m B) (c : V → Label ((s.N*s.L+(m+1))*B) t)
    (v : V) (i : Fin (t+1)) := readSite s (name n c i v)

def needed (s : Scale) (G : Map V) (n : V → Space s m B)
    (c : V → Label ((s.N*s.L+(m+1))*B) t) (site : V → RingHost.Site s) (v : V) :=
  regionSites G (part n c) site (traceOf s n c) (part n c v)

variable {G : Map V} {site : V → RingHost.Site s} {n : V → Space s m B}
  {c : V → Label ((s.N*s.L+(m+1))*B) t}

theorem name_real (real : ∀ v, ∃ a : Fin B, n v = pack s m (site v) a)
    (hn : Injective n) (h : Valid G n Q c) (w : V) (j : Fin (t+1)) :
    ∃ a : Fin B, name n c j w = pack s m (traceOf s n c w j) a := by
  obtain ⟨u,_,eq⟩ := (leaders hn h j).leader w
  obtain ⟨a,he⟩ := real u
  exact ⟨a,by rw [traceOf,←eq,he,readSite_pack]⟩

theorem site_dictionary (real : ∀ v, ∃ a : Fin B, n v = pack s m (site v) a)
    (hn : Injective n) (h : Valid G n Q c) (v : V) {S : Finset (RingHost.Site s)}
    (hs : S.card ≤ m) (sub : needed s G n c site v ⊆ S) :
    Dictionary (table s B S hs) G n c v := by
  constructor
  · intro w same
    obtain ⟨a,eq⟩ := real w
    rw [eq,table_range]
    exact sub ((mem_regionSites ..).mpr (.inl ⟨w,same,rfl⟩))
  · rintro ⟨w,i⟩ same outside j
    obtain ⟨a,eq⟩ := name_real real hn h (G.flip (w,i)).1 j
    rw [eq,table_range]
    exact sub ((mem_regionSites ..).mpr (.inr (.inr
      ⟨w,same,i,fun he => outside (he.trans same),j,rfl⟩)))

set_option exponentiation.threshold 5000
abbrev cap (s : Scale) := s.B (10^951)
abbrev pad (s : Scale) := 2 ^ s.B 115
abbrev depth (s : Scale) := 128 * roundsBits s.mesoShrink
abbrev price (s : Scale) := 2 * s.mesoShrink
abbrev Global (s : Scale) := (s.N*s.L + (cap s+1))*pad s
abbrev Local (s : Scale) := (cap s+1)*pad s
abbrev Post (s : Scale) := Packet (Local s) (depth s) (price s)

section
variable {n : V → Fin (Global s)} {c : V → Label (Global s) (depth s)}

theorem real_packet (real : ∀ v, ∃ a : Fin (pad s), n v = pack s (cap s) (site v) a)
    (hn : Injective n) (h : Valid G n (price s) c)
    (small : ∀ v, Nat.card {w // part n c w = part n c v} ≤ s.mesoSize)
    (v : V) (S : Finset (RingHost.Site s)) (hs : S.card ≤ cap s)
    (sub : needed s G n c site v ⊆ S) :
    ∃! z : Post s,
      expand (table s (pad s) S hs) z = report (price s) G n c v ∧ accepts z := by
  have hsize : s.mesoSize ≤ Local s := by diag_bound s
  have ll : price s ≤ Local s := load_small s (Nat.succ_pos _)
  exact (site_dictionary real hn h v hs sub).short_packet hn h
    (fun w => (small w).trans hsize) (ll.trans (Nat.le_succ _))

theorem needed_small (G : Map V) (site : V → RingHost.Site s)
    (n : V → Fin (Global s)) (c : V → Label (Global s) (depth s)) (v : V)
    (small : Nat.card {w // part n c w = part n c v} ≤ s.mesoSize) :
    (needed s G n c site v).card ≤ cap s :=
  region_small G (part n c) site (traceOf s n c) (part n c v) small (rounds_small s)

/-- A concrete packet for the canonical dictionary of each block. -/
theorem packets (real : ∀ v, ∃ a : Fin (pad s), n v = pack s (cap s) (site v) a)
    (hn : Injective n) (h : Valid G n (price s) c)
    (small : ∀ v, Nat.card {w // part n c w = part n c v} ≤ s.mesoSize) :
    ∃! z : V → Post s, ∀ v,
      expand (table s (pad s) (needed s G n c site v)
        (needed_small G site n c v (small v))) (z v) = report (price s) G n c v ∧ accepts (z v) := by
  have all (v : V) := real_packet real hn h small v _ (needed_small G site n c v (small v))
    (Finset.Subset.refl _)
  choose z yes uniq using all
  exact ⟨z,yes,fun w hw => funext fun v => uniq v (w v) (hw v)⟩
end

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end
