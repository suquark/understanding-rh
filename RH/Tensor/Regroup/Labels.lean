module
public import RH.Tensor.Regroup.LabelCost
public import RH.Tensor.Regroup.Bounds
public import RH.Tensor.Regroup.Assembly
public import RH.Tensor.Regroup.Source

/-! The rank dictionary for the display constructed from an original graph.
Each site in a part has a displayed occurrence in that part. At a cut,
the remote track supplies all its intermediate sites. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
open scoped Classical
local instance {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s

variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Fintype V]

structure RankInput (G : Map V) (p : V → Full s) (m : V → Option (Display B))
    (site : V → RingHost.Site s) (trace : V → Track s) : Prop where
  owner : ∀ v, ∀ u ∈ m v, u.part = p v
  site_eq : ∀ v, ∀ u ∈ m v, u.site = site v
  own : ∀ v, ∀ u ∈ m v, u.own = trace v
  other : ∀ v, ∀ u ∈ m v, ∀ i, u.other i =
    if p (G.flip (v,i)).1 = p v then trace v else trace (G.flip (v,i)).1
  shown : ∀ v i, p (G.flip (v,i)).1 ≠ p v → ∃ u, m v = some u
  visible : ∀ v, ∃ w, p w = p v ∧ site w = site v ∧ ∃ u, m w = some u
  inside : ∀ v j, ∃ w, p w = p v ∧ site w = trace v j

namespace RankInput
variable {G : Map V} {p : V → Full s} {m : V → Option (Display B)}
  {site : V → RingHost.Site s} {trace : V → Track s} (h : RankInput G p m site trace)
include h

theorem basic (a : Full s) (q : RingHost.Site s) :
    (∃ k i, (a,k,i,q) ∈ ((allRows m).bind Display.requests).map PublicLabels.basic) ↔
      (∃ v, p v = a ∧ site v = q) ∨ RankSep.atCut G p trace a q := by
  rw [Display.basic_iff]
  constructor
  · rintro ⟨u,hu,ha,he⟩
    obtain ⟨v,hv⟩ := mem_allRows.mp hu
    have pa := (h.owner v u hv).symm.trans ha
    have localSite (j) (hj : trace v j = q) : ∃ w, p w = a ∧ site w = q := by
      obtain ⟨w,hw,eq⟩ := h.inside v j
      exact ⟨w,hw.trans pa,eq.trans hj⟩
    rcases he with ⟨j,hj⟩|⟨i,j,hj⟩
    · rw [h.own v u hv] at hj
      exact .inl (localSite j hj)
    · rw [h.other v u hv i] at hj
      by_cases e : p (G.flip (v,i)).1 = p v
      · rw [ite_eq_left e] at hj
        exact .inl (localSite j hj)
      · rw [ite_eq_right e] at hj
        exact .inr ⟨v,pa,i,e,j,hj⟩
  · rintro (⟨v,ha,hq⟩|⟨v,ha,i,hc,j,hq⟩)
    · obtain ⟨w,hw,hs,u,hu⟩ := h.visible v
      exact ⟨u,mem_allRows.mpr ⟨w,hu⟩,(h.owner w u hu).trans (hw.trans ha),
        .inl ⟨0,(h.site_eq w u hu).trans (hs.trans hq)⟩⟩
    · obtain ⟨u,hu⟩ := h.shown v i hc
      refine ⟨u,mem_allRows.mpr ⟨v,hu⟩,(h.owner v u hu).trans ha,?_⟩
      exact .inr ⟨i,j,by rwa [h.other v u hu i,ite_eq_right hc]⟩

theorem active (a : Full s) (q : RingHost.Site s) :
    (∃ u ∈ PublicLabels.requests ((allRows m).bind Display.requests),
      u.1.1 = a ∧ u.1.2.2.2 = q) ↔ ∃ v, p v = a ∧ site v = q := by
  rw [Display.active_iff]
  constructor
  · rintro ⟨u,hu,ha,hs⟩
    obtain ⟨v,hv⟩ := mem_allRows.mp hu
    exact ⟨v,(h.owner v u hv).symm.trans ha,(h.site_eq v u hv).symm.trans hs⟩
  · rintro ⟨v,ha,hs⟩
    obtain ⟨w,hw,he,u,hu⟩ := h.visible v
    exact ⟨u,mem_allRows.mpr ⟨w,hu⟩,(h.owner w u hu).trans (hw.trans ha),
      (h.site_eq w u hu).trans (he.trans hs)⟩

theorem scope_eq :
    PublicLabels.scope (RingHost.near s) ((allRows m).bind Display.requests) = RankSep.regionSites G p site trace :=
  funext fun a => RankSep.scope_eq G p site trace a _ (h.basic a) (h.active a)

theorem ranks
    (hk : ∀ v, ∀ u ∈ m v, u.stations.val = (RankSep.regionSites G p site trace (p v)).card)
    (hf : ∀ v, ∀ u ∈ m v, u.row.file =
      fun j => PublicLabels.number (cap s) (RankSep.regionSites G p site trace (p v))
        (RingHost.near s u.site j))
    (ho : ∀ v, ∀ u ∈ m v, ∀ j, (finProdFinEquiv.symm (u.selfPath.1 j)).1 =
      PublicLabels.number (cap s) (RankSep.regionSites G p site trace (p v)) (u.own j))
    (ht : ∀ v, ∀ u ∈ m v, ∀ i j, (finProdFinEquiv.symm ((u.row.incoming i).1 j)).1 =
      PublicLabels.number (cap s) (RankSep.regionSites G p site trace (p v)) (u.other i j)) :
    PublicLabels.Honest (RingHost.near s) ((allRows m).bind Display.requests) := by
  apply Display.honest _ _ h.scope_eq
  all_goals
    intro u hu
    obtain ⟨v,hv⟩ := mem_allRows.mp hu
    rw [h.owner v u hv]
  · exact hk v u hv
  · exact hf v u hv
  · exact ho v u hv
  · exact ht v u hv

end RankInput
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! A pattern constructed from an accepted old configuration already
provides the two coverage conditions in RankInput. The present site
occurs at a cut, and each name on its track has a leader in the same part. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Pattern
open Separator
open scoped Classical

variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
    {t : B.Deal x} {G : Map V} {z : V → B.Record} {c : Code B}
    {a : RankSep.Record s V} {p : V → Full s} {m : V → Option (Display B)}
    (h : Pattern c G z a p)

include h

theorem rankRegion (v : V) :
    RankSep.regionSites G p (places z) (pathAt c z a) (p v) = a.sets v := by
  rw [h.checked.exact_sites v,RankSep.needed]
  ext q
  rw [RankSep.mem_regionSites,RankSep.mem_regionSites]
  simp only [RankSep.atCut,h.parts,packed_injective.eq_iff,ne_eq,pathAt]

theorem rankInput (src : Source t G z)
    (owner : ∀ v u, m v = some u → u.part = p v)
    (own : ∀ v u, m v = some u → u.own = pathAt c z a v)
    (other : ∀ v u, m v = some u → ∀ i, u.other i =
      if p (G.flip (v,i)).1 = p v then pathAt c z a v else pathAt c z a (G.flip (v,i)).1)
    (shown : ∀ d, G.crosses p d → ∃ u, m d.1 = some u) :
    RankInput G p m (places z) (pathAt c z a) := by
  refine ⟨owner,fun v u hu => ?_,own,other,fun v i e => shown (v,i) (Ne.symm e),?_,?_⟩
  · exact (congrFun (own v u hu) 0).trans (pathAt_zero c z a v)
  · intro v
    obtain ⟨d,hd,hs,cut⟩ := h.has_cut src v
    exact ⟨d.1,hd,hs,shown d cut⟩
  · intro v j
    obtain ⟨w,hw,hs⟩ := RankSep.name_site (address_real c z) (src.injective c)
      h.checked.valid v j
    exact ⟨w,h.same.mp hw,hs⟩

theorem scope_at (input : RankInput G p m (places z) (pathAt c z a)) (v : V) :
    PublicLabels.scope (RingHost.near s) ((allRows m).bind Display.requests) (p v) = a.sets v := by
  rw [input.scope_eq,h.rankRegion v]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Pattern
end
end

/-! Read the ranks of the own and remote histories from an actual pattern.
Only crossing ports use a different track. The identity of the public
part follows from the last name of the own track. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Pattern
open Separator
open scoped Classical
local instance {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s

variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
    {t : B.Deal x} {G : Map V} {z : V → B.Record} {c : Code B}
    {a : RankSep.Record s V} {p : V → Full s} {m : V → Option (Display B)}
    (h : Pattern c G z a p)

include h

theorem partOfDisplay {v : V} {u : Display B}
    (hn : u.row.note = a.posts v) (ho : u.own = pathAt c z a v) :
    u.part = p v := by
  rw [Display.part,Display.ownName,ho,Display.selfPath,Alphabet.current,hn]
  exact (h.own v).terminal h

theorem rankHonest (src : Source t G z) (input : RankInput G p m (places z) (pathAt c z a))
    (note : ∀ v u, m v = some u → u.row.note = a.posts v)
    (hk : ∀ v u, m v = some u → u.stations.val = (a.sets v).card)
    (hf : ∀ v u, m v = some u → u.row.file =
      fun j => PublicLabels.number (cap s) (a.sets v) (RingHost.near s (places z v) j)) :
    PublicLabels.Honest (RingHost.near s) ((allRows m).bind Display.requests) := by
  apply input.ranks
  · intro v u hu
    rw [h.rankRegion]
    exact hk v u hu
  · intro v u hu
    rw [h.rankRegion,input.site_eq v u hu]
    exact hf v u hu
  · intro v u hu j
    rw [h.rankRegion,input.own v u hu,Display.selfPath,Alphabet.current,note v u hu]
    exact (h.own v).rank h src j
  · intro v u hu i j
    rw [h.rankRegion,input.other v u hu i,Alphabet.incoming,Alphabet.current,note v u hu]
    by_cases he : p (G.flip (v,i)).1 = p v
    · rw [h.inside v i he,ite_eq_left he]
      exact (h.own v).rank h src j
    · obtain ⟨b,hb,f⟩ := h.outside v i he
      rw [hb,ite_eq_right he]
      exact f.rank h src j

theorem ranksOfDisplay (src : Source t G z)
    (note : ∀ v u, m v = some u → u.row.note = a.posts v)
    (own : ∀ v u, m v = some u → u.own = pathAt c z a v)
    (other : ∀ v u, m v = some u → ∀ i, u.other i =
      if p (G.flip (v,i)).1 = p v then pathAt c z a v else pathAt c z a (G.flip (v,i)).1)
    (shown : ∀ d, G.crosses p d → ∃ u, m d.1 = some u)
    (hk : ∀ v u, m v = some u → u.stations.val = (a.sets v).card)
    (hf : ∀ v u, m v = some u → u.row.file =
      fun j => PublicLabels.number (cap s) (a.sets v) (RingHost.near s (places z v) j)) :
    PublicLabels.Honest (RingHost.near s) ((allRows m).bind Display.requests) := by
  have input := h.rankInput src (fun v u hu =>
    h.partOfDisplay (note v u hu) (own v u hu)) own other shown
  exact h.rankHonest src input note hk hf

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Pattern
end
end
