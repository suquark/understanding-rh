module
public import RH.Tensor.Regroup.Regions
public import RH.Tensor.Regroup.Reports

/-! The public station table fixes the long names of every displayed
history, including the record itself and its final block key. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
open scoped Classical
local instance {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s

local instance {s : Scale} : LE (RingHost.Site s) := (RingHost.siteOrder s).toLE
variable {s : Scale} {B : RingHost.Bus s}

def packed (x : Full s) : Fin (size s) := RankSep.pack s (cap s) x.1 x.2

theorem packed_injective : Function.Injective (packed (s:=s)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hp := finProdFinEquiv.injective h
  exact Prod.ext ((RankSep.siteOrder s).injective
    (Fin.ext (congrArg (@Fin.val (s.N*s.L + (cap s + 1))) (Prod.mk.inj hp).1))) (Prod.mk.inj hp).2

namespace Display
variable (u : Display B)

def Sent (r : Multiset (Ask s)) : Prop := ∀ x ∈ u.requests, x ∈ r

variable {u} {r : Multiset (Ask s)}

theorem Sent.active (hr : u.Sent r) :
    (u.claim u.site u.row.name,u.row.file) ∈ PublicLabels.requests r := by
  exact (Multiset.mem_filterMap ..).mpr ⟨_,hr (.inr _) (Multiset.mem_add.mpr
    (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))))),rfl⟩

theorem Sent.own (hr : u.Sent r) (j : Times s) :
    u.claim (u.own j) (u.selfPath.1 j) ∈ r.map PublicLabels.basic := by
  refine Multiset.mem_map.mpr ⟨_,hr (.inl _) ?_,rfl⟩
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
    (.inr (Multiset.mem_tab.mpr ⟨j,rfl⟩))))

theorem Sent.remote (hr : u.Sent r) (i : Port) (j : Times s) :
    u.claim (u.other i j) ((u.row.incoming i).1 j) ∈ r.map PublicLabels.basic := by
  refine Multiset.mem_map.mpr ⟨_,hr (.inl _) ?_,rfl⟩
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_tab.mpr ⟨(i,j),rfl⟩))

theorem Sent.site_mem (hr : u.Sent r) : u.site ∈ PublicLabels.scope (RingHost.near s) r u.part :=
  (PublicLabels.mem_scope _).mpr (.inl ⟨_,_,hr.own 0⟩)

theorem Sent.file (hr : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r) :
    u.row.file = fun j =>
      PublicLabels.number (cap s) (PublicLabels.scope (RingHost.near s) r u.part)
        (RingHost.near s u.site j) :=
  funext (h.tables _ hr.active)

theorem Sent.count (hr : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r) :
    u.stations.val = (PublicLabels.scope (RingHost.near s) r u.part).card :=
  (h.names _ (hr.own 0)).1

theorem Sent.short (hr : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r) :
    (PublicLabels.scope (RingHost.near s) r u.part).card ≤ cap s :=
  (hr.count h).symm.le.trans (Nat.le_of_lt_succ u.stations.isLt)

theorem Sent.rank (hr : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r) :
    u.row.rank = PublicLabels.number (cap s) (PublicLabels.scope (RingHost.near s) r u.part) u.site :=
  (h.names _ (PublicLabels.request_basic hr.active)).2

def Sent.dict (hr : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r) : Fin (localSize s) ↪o Fin (size s) :=
  RankSep.table s (pad s) _ (hr.short h)

theorem Sent.lookup (hr : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r)
    {p : RingHost.Site s} {i : Fin (localSize s)} (hp : u.claim p i ∈ r.map PublicLabels.basic) :
    hr.dict h i = packed (fullName p i) := by
  have e := RankSep.request_lookup s r h (u.claim p i) hp (hr.short h)
    (finProdFinEquiv.symm i).2
  change hr.dict h (finProdFinEquiv (finProdFinEquiv.symm i)) = _ at e
  rwa [Equiv.apply_symm_apply] at e

theorem Sent.own_name (hr : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r) (j : Times s) :
    hr.dict h (u.selfPath.1 j) = packed (u.ownName j) := hr.lookup h (hr.own j)

theorem Sent.other_name (hr : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r) (i : Port) (j : Times s) :
    hr.dict h ((u.row.incoming i).1 j) = packed ((u.there i).2.1 j) :=
  hr.lookup h (hr.remote i j)

theorem Sent.key (hr : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r) :
    hr.dict h u.row.key = RankSep.pack s (cap s) u.part.1 u.part.2 :=
  hr.own_name h (Fin.last _)

theorem Sent.name (hr : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r) :
    hr.dict h u.row.name = RankSep.pack s (cap s) u.site (finProdFinEquiv.symm u.row.name).2 :=
  hr.own_name h 0

end Display
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
