module
public import RH.Tensor.Regroup.StationCodes
public import RH.Tensor.Regroup.Reports
public import RH.Tensor.Regroup.Regions
import RH.Tactics.Diagonal

/-! The actual display sends one table request and all the rank-only
requests on its five tracks. Auxiliary rows use exactly the displayed
part names. They do not count as additional letters or additional roots. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
open PublicLabels Params

local instance {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
open scoped Classical
set_option exponentiation.threshold 5000
variable {s : Scale} {B : RingHost.Bus s}

abbrev keyCodec (s : Scale) : Codec (Key s) :=
  (Sized.key s).prod (Codec.tiny (Option (Fin (localSize s))))

def rankFee (u : Display B) := (u.requests.map (requestFee (RingHost.near s))).sum

theorem sum_rankFee (m : Multiset (Display B)) :
    (m.map rankFee).sum = ((m.bind requests).map (requestFee (RingHost.near s))).sum := by
  rw [Multiset.map_bind,Multiset.sum_bind]
  rfl

theorem requests_card (u : Display B) : u.requests.card = 1 + (count s+1) + 4*(count s+1) := by
  rw [requests,Multiset.card_add,Multiset.card_add,Multiset.card_singleton,
    Multiset.card_tab,Multiset.card_tab,Nat.card_prod,Nat.card_fin,Nat.card_fin]

theorem count_small (s : Scale) : count s ≤ s.B 5 := by
  unfold count
  exact (Nat.mul_le_mul_left _ (Separator.RankSep.bits_le s)).trans (by diag_bound s)

theorem bound_requests (m : Multiset (Display B)) :
    (m.bind requests).card ≤ m.card * s.B 6 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    rw [Multiset.cons_bind,Multiset.card_add,requests_card,Multiset.card_cons,
      Nat.add_mul,one_mul,Nat.add_comm _ (s.B 6)]
    exact Nat.add_le_add (by diag_bound s [count_small s]) ih

theorem in_key (u : Display B) {x} (hx : x ∈ u.requests) : reqKey x = u.part := by
  rw [requests,Multiset.mem_add,Multiset.mem_add,Multiset.mem_singleton,
    Multiset.mem_tab,Multiset.mem_tab] at hx
  rcases hx with (rfl|⟨_,rfl⟩)|⟨_,rfl⟩ <;> rfl

theorem request_keys (m : Multiset (Display B)) (a : Full s) :
    a ∈ (m.bind requests).map reqKey ↔ a ∈ m.map part := by
  rw [Multiset.mem_map,Multiset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,hu,he⟩ := Multiset.mem_bind.mp hx
    exact ⟨u,hu,(in_key u he).symm⟩
  · rintro ⟨u,hu,rfl⟩
    have e : (Sum.inr (u.claim u.site u.row.name,u.row.file) : Ask s) ∈ u.requests :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton.mpr rfl))))
    exact ⟨_,Multiset.mem_bind.mpr ⟨u,hu,e⟩,rfl⟩

variable {m : Multiset (Display B)}
  {z : Multiset (PublicLabels.Grant (Full s) (RingHost.Site s) (cap s))}

theorem row_keys (h : Paid (RingHost.near s) (terminals Mark.last s) (m.bind requests) z)
    (a : Full s) : a ∈ z.map rowKey ↔ a ∈ m.map part :=
  (PublicLabels.row_keys _ h).trans (request_keys m a)

theorem demand_cap (hm : m.card ≤ terminals posts s) :
    (m.bind requests).card * 4 ≤ terminals Mark.last s := by
  refine (Nat.mul_le_mul_right _ ((bound_requests m).trans
    (Nat.mul_le_mul_right _ hm))).trans ?_
  unfold terminals
  diag_bound s

theorem admissible (hm : m.card ≤ terminals posts s) :
    Honest (RingHost.near s) (m.bind requests) ↔
      ∃! z, Billed (RingHost.near s) (terminals Mark.last s) (m.bind requests) z :=
  billed_iff _ (demand_cap hm)

theorem total_small (hm : m.card ≤ terminals posts s)
    (h : Paid (RingHost.near s) (terminals Mark.last s) (m.bind requests) z) :
    m.card + z.card ≤ terminals posts s * Register.fuel s := by
  have hi := (bound_requests m).trans (Nat.mul_le_mul_right _ hm)
  refine (Nat.add_le_add hm (h.small.trans ((raised_le _ _).trans
    (Nat.mul_le_mul_right _ hi)))).trans ?_
  unfold terminals
  diag_bound s

theorem cap_bits (s : Scale) : terminals Mark.last s ≤ 2 ^ Sized.init s := by
  unfold terminals
  diag_bound s

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
end
end

/-! Project the basic and active requests of a displayed multiset.
The first vertex of an own track is the very same station as the one
asking for a file, so it adds no new station to the support. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
open PublicLabels
open scoped Classical
local instance {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s

variable {s : Scale} {B : RingHost.Bus s} (m : Multiset (Display B))

theorem basic_mem (x : Claim (Full s) (RingHost.Site s) (cap s)) :
    x ∈ (m.bind requests).map basic ↔
    ∃ u ∈ m, (∃ j, u.claim (u.own j) (u.selfPath.1 j) = x) ∨
      ∃ i j, u.claim (u.other i j) ((u.row.incoming i).1 j) = x := by
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨u,hu,hx⟩ := Multiset.mem_bind.mp hy
    refine ⟨u,hu,?_⟩
    rw [requests,Multiset.mem_add,Multiset.mem_add,Multiset.mem_singleton,
      Multiset.mem_tab,Multiset.mem_tab] at hx
    rcases hx with (rfl|⟨j,rfl⟩)|⟨⟨i,j⟩,rfl⟩
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inl ⟨j,rfl⟩
    · exact Or.inr ⟨i,j,rfl⟩
  · rintro ⟨u,hu,⟨j,rfl⟩|⟨i,j,rfl⟩⟩
    · refine ⟨Sum.inl _,Multiset.mem_bind.mpr ⟨u,hu,?_⟩,rfl⟩
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inr (Multiset.mem_tab.mpr ⟨j,rfl⟩))))
    · refine ⟨Sum.inl _,Multiset.mem_bind.mpr ⟨u,hu,?_⟩,rfl⟩
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_tab.mpr ⟨(i,j),rfl⟩))

theorem active_mem (v : Pair (Full s) (RingHost.Site s) (cap s)) :
    v ∈ PublicLabels.requests (m.bind requests) ↔
    ∃ u ∈ m, (u.claim u.site u.row.name,u.row.file) = v := by
  rw [PublicLabels.requests,Multiset.mem_filterMap]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨u,hu,hy⟩ := Multiset.mem_bind.mp hx
    rw [requests,Multiset.mem_add,Multiset.mem_add,Multiset.mem_singleton,
      Multiset.mem_tab,Multiset.mem_tab] at hy
    rcases hy with (rfl|⟨j,rfl⟩)|⟨i,rfl⟩
    · exact ⟨u,hu,Option.some.inj he⟩
    · cases he
    · cases he
  · rintro ⟨u,hu,rfl⟩
    exact ⟨.inr _,Multiset.mem_bind.mpr ⟨u,hu,Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))))⟩,rfl⟩

theorem basic_iff (a : Full s) (p : RingHost.Site s) :
    (∃ k i, (a,k,i,p) ∈ (m.bind requests).map basic) ↔
    ∃ u ∈ m, u.part = a ∧ ((∃ j, u.own j = p) ∨ (∃ i j, u.other i j = p)) := by
  simp only [basic_mem]
  constructor
  · rintro ⟨k,i,u,hu,⟨j,e⟩|⟨b,j,e⟩⟩
    · exact ⟨u,hu,congrArg Prod.fst e,.inl ⟨j,
        congrArg (fun x : Claim (Full s) (RingHost.Site s) (cap s) => x.2.2.2) e⟩⟩
    · exact ⟨u,hu,congrArg Prod.fst e,.inr ⟨b,j,
        congrArg (fun x : Claim (Full s) (RingHost.Site s) (cap s) => x.2.2.2) e⟩⟩
  · rintro ⟨u,hu,rfl,⟨j,rfl⟩|⟨b,j,rfl⟩⟩
    · exact ⟨_,_,u,hu,.inl ⟨j,rfl⟩⟩
    · exact ⟨_,_,u,hu,.inr ⟨b,j,rfl⟩⟩

theorem active_iff (a : Full s) (p : RingHost.Site s) :
    (∃ v ∈ PublicLabels.requests (m.bind requests), v.1.1 = a ∧ v.1.2.2.2 = p) ↔
    ∃ u ∈ m, u.part = a ∧ u.site = p := by
  simp only [active_mem]
  constructor
  · rintro ⟨v,⟨u,hu,rfl⟩,e,g⟩
    exact ⟨u,hu,e,g⟩
  · rintro ⟨u,hu,rfl,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,rfl,rfl⟩

theorem honest (S : Full s → Finset (RingHost.Site s)) (hs : scope (RingHost.near s) (m.bind requests) = S)
    (hk : ∀ u ∈ m, u.stations.val = (S u.part).card)
    (hf : ∀ u ∈ m, u.row.file =
      fun j => number (cap s) (S u.part) (RingHost.near s u.site j))
    (ho : ∀ u ∈ m, ∀ j, (finProdFinEquiv.symm (u.selfPath.1 j)).1 =
      number (cap s) (S u.part) (u.own j))
    (ht : ∀ u ∈ m, ∀ i j, (finProdFinEquiv.symm ((u.row.incoming i).1 j)).1 =
      number (cap s) (S u.part) (u.other i j)) :
    Honest (RingHost.near s) (m.bind requests) := by
  constructor
  · intro x hx
    rw [hs]
    rcases (basic_mem m x).mp hx with ⟨u,hu,⟨j,rfl⟩|⟨i,j,rfl⟩⟩
    · exact ⟨hk u hu,ho u hu j⟩
    · exact ⟨hk u hu,ht u hu i j⟩
  · intro v hv j
    rw [hs]
    obtain ⟨u,hu,rfl⟩ := (active_mem m v).mp hv
    exact congrFun (hf u hu) j

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
end
end
