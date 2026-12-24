module
public import RH.Tensor.Regroup.Sites
public import RH.Tensor.Planar.DiskRouting
public import RH.Tensor.Regroup.Maps
import RH.Tactics.Diagonal

/-! Concrete bounds for the canonical separator. The local rankings are
not an assumption of the separator existence or uniqueness theorem. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function
set_option exponentiation.threshold 5000

variable (s : Scale)

theorem bits_le : roundsBits s.mesoShrink ≤ 10^905*s.T := by
  have h : 4 * (2*s.mesoShrink) + 1 ≤ 2^(10^905*s.T) := by diag_bound s
  have pos : 4 * (2*s.mesoShrink) ≠ 0 :=
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (s.B_pos _))).ne'
  apply Nat.succ_le_of_lt
  exact lt_of_not_ge (fun bad => (Nat.not_lt.mpr ((Nat.le_log2 pos).mp bad)) h)

theorem cut_cap : cutCap s.mesoShrink ≤ s.mesoSize := by
  unfold cutCap
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 33) (Nat.mul_le_mul_left 128 (bits_le s)))).trans ?_
  diag_bound s

variable {V : Type} [Fintype V] {G : Map V} {n : V → Fin (Global s)}
  {c : V → Label (Global s) (depth s)}

theorem unique (G : Map V) (n : V → Fin (Global s)) (hn : Injective n) :
    ∃! c : V → Label (Global s) (depth s), Valid G n (price s) c :=
  (replay G n hn (price s) (roundsBits s.mesoShrink) (a:=s.mesoShrink)
    le_rfl (roundsBits_cover _) (cut_cap s)).1

theorem cut (hn : Injective n) (h : Valid G n (price s) c) :
    Cut G n (part n c) s.mesoShrink s.mesoSize :=
  (replay G n hn (price s) (roundsBits s.mesoShrink) (a:=s.mesoShrink)
    le_rfl (roundsBits_cover _) (cut_cap s)).2 c h

structure Bounds (G : Map V) (n : V → Fin (Global s)) (c : V → Label (Global s) (depth s)) :
    Prop where
  valid : Valid G n (price s) c
  cut : Cut G n (part n c) s.mesoShrink s.mesoSize
  ubound : s.mesoShrink * G.cross (part n c) ≤ Nat.card V + s.mesoSize * (s.N*s.L)
  groups : Nat.card (Set.range (part n c)) ≤ G.cross (part n c) + 1

theorem bounds (hn : Injective n) (h : Valid G n (price s) c)
    (conn : G.Preconn) (lim : G.Limited (s.N*s.L)) : Bounds s G n c := by
  have cert := cut s hn h
  exact ⟨h,cert,cert.bound _ (SparseGenus.pairStep lim),
    G.card_range_le_cross_add_one conn _⟩

namespace Bounds
variable {s}

omit [Fintype V] in
theorem cross_le (h : Bounds s G n c)
    (size : Nat.card V ≤ s.N * s.B (peak + gap/4)) :
    G.cross (part n c) ≤ s.N * s.B (peak - 3*gap/2) := by
  apply (Nat.mul_le_mul_left_iff (show 0 < s.mesoShrink from s.B_pos _)).mp
  exact h.ubound.trans (by diag_bound s [size])

end Bounds

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! Every name in a vertex's private history comes from a vertex in the
same final group. Displaying those histories cannot enlarge the site set. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function
variable {s : Scale} {V : Type} [Fintype V] {m B t Q : ℕ}
  {G : Map V} {site : V → RingHost.Site s} {n : V → Space s m B}
  {c : V → Label ((s.N*s.L+(m+1))*B) t}
  (real : ∀ v, ∃ a : Fin B, n v = pack s m (site v) a)
  (hn : Injective n) (h : Valid G n Q c)

include real hn h in
theorem name_site (v : V) (j : Fin (t+1)) :
    ∃ w, part n c w = part n c v ∧ site w = traceOf s n c v j := by
  obtain ⟨w,hs,he⟩ := (leaders hn h j).leader v
  obtain ⟨a,ha⟩ := real w
  refine ⟨w, coarser hn h j hs,?_⟩
  rw [traceOf,← he,ha,readSite_pack]

include real in
omit [Fintype V] in
theorem first_site (v : V) : traceOf s n c v 0 = site v := by
  obtain ⟨a,ha⟩ := real v
  change readSite s (m:=m) (B:=B) (n v) = site v
  rw [ha,readSite_pack]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! The global histories need not be guessed in addition to the short
packets. The translated centres recover all labels, and checked neighbours
force the original local test on the recovered graph. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function
variable {s : Scale} {V : Type} [Fintype V] {G : Map V}
  {site : V → RingHost.Site s} {n : V → Fin (Global s)}
  {c : V → Label (Global s) (depth s)}

structure Record (s : Scale) (V : Type) where
  sets : V → Finset (RingHost.Site s)
  fits : ∀ v, (sets v).card ≤ cap s
  posts : V → Post s

namespace Record
variable (a : Record s V)

def names (v : V) : Fin (Local s) ↪o Fin (Global s) :=
  table s (pad s) (a.sets v) (a.fits v)

def full (v : V) := expand (a.names v) (a.posts v)

def decode (v : V) : Label (Global s) (depth s) := (a.full v).1.2

structure Checked (G : Map V) (n : V → Fin (Global s)) (site : V → RingHost.Site s) : Prop where
  localOK (v) : accepts (a.posts v)
  vertex (v) : (a.full v).1.1 = n v
  edge (v) (i) : (a.full v).2 i =
    peer (price s) (n v,a.decode v) ((n (G.flip (v,i)).1,a.decode (G.flip (v,i)).1),(G.flip (v,i)).2)
  exact_sites (v) : a.sets v = needed s G n a.decode site v

variable {a}

theorem Checked.report_eq (h : a.Checked G n site) (v : V) :
    a.full v = report (price s) G n a.decode v :=
  Prod.ext (Prod.ext (h.vertex v) rfl) (funext (h.edge v))

theorem Checked.valid (h : a.Checked G n site) :
    Valid G n (price s) a.decode :=
  valid_of_packets a.names a.posts h.localOK h.report_eq

theorem Checked.unique (h : a.Checked G n site) {b : Record s V}
    (g : b.Checked G n site) (hn : Injective n) : a = b := by
  have hd := (RankSep.unique s G n hn).unique h.valid g.valid
  have hs : a.sets = b.sets := by
    funext v
    rw [h.exact_sites,g.exact_sites,hd]
  have hp : a.posts = b.posts := by
    have tr : a.names = b.names := by
      funext v
      unfold names
      simp only [hs]
    funext v
    apply expand_injective (a.names v)
    change a.full v = _
    rw [h.report_eq,hd,←g.report_eq]
    unfold full
    rw [tr]
  cases a
  cases b
  cases hs
  cases hp
  rfl

theorem of_global (real : ∀ v, ∃ a : Fin (pad s), n v = pack s (cap s) (site v) a)
    (hn : Injective n) (h : Valid G n (price s) c)
    (small : ∀ v, Nat.card {w // part n c w = part n c v} ≤ s.mesoSize) :
    ∃ a : Record s V, a.Checked G n site ∧ a.decode = c := by
  obtain ⟨z,hz,_⟩ := packets real hn h small
  let a : Record s V := ⟨needed s G n c site,
    fun v => needed_small G site n c v (small v), z⟩
  have full (v) : a.full v = report (price s) G n c v := (hz v).1
  have decode : a.decode = c := funext fun v => congrArg (fun r => r.1.2) (full v)
  refine ⟨a,⟨fun v => (hz v).2,fun v => congrArg (fun r => r.1.1) (full v),?_,?_⟩,decode⟩
  · intro v i
    rw [full,decode]
    rfl
  · intro v
    rw [decode]

/-- Only the original map and injective real vertex names are inputs.
The large separator labels are reconstructed, not another choice. -/
theorem exactly_once (real : ∀ v, ∃ a : Fin (pad s), n v = pack s (cap s) (site v) a)
    (G : Map V) (hn : Injective n) : ∃! a : Record s V, a.Checked G n site := by
  obtain ⟨c,h,_⟩ := RankSep.unique s G n hn
  obtain ⟨a,ok,_⟩ := of_global real hn h (fun v => (cut s hn h).small _)
  exact ⟨a,ok,fun b hb => hb.unique ok hn⟩

end Record
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end
