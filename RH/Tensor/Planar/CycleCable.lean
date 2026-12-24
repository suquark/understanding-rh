module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Planar.DiskCable
import RH.Tensor.Planar.StripArea
import Mathlib.Algebra.BigOperators.Fin

/-!
A site has three ordered cables, leading to its predecessor, its successor
and the site at the address obtained by flipping the designated bit. At
the far end the predecessor and successor roles exchange. The bit order
reverses on all three cables.

One scalar test per site suffices. The test sums the horizontal component
of the flow on the successor cable. If all tests vanish, reversal gives
zero on every predecessor cable. Conservation of flow on each site panel
then gives zero on its third cable. The resulting block areas cancel in
pairs across the network.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
open Map

structure Network (S : Type) where
  near : S → Fin 3 → S
  rev : Fin 3 → Fin 3
  rev_zero : rev 0 = 1
  rev_rev : Function.Involutive rev
  near_rev (p i) : near (near p i) (rev i) = p

namespace Network
variable {S : Type} (C : Network S) {n a : ℕ}

def mate (d : S × Fin 3) := (C.near d.1 d.2,C.rev d.2)

theorem mate_twice : Function.Involutive C.mate :=
  fun d => Prod.ext (C.near_rev d.1 d.2) (C.rev_rev d.2)

def cableTerm (a : ℕ) (i : Fin 3) (j : Fin n) : Fin (a + 3*n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))

theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (cableTerm (n := n) a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective

def cableFlip (x : Σ _p : S, Fin 3 × Fin n) : Σ _p : S, Fin 3 × Fin n :=
  ⟨C.near x.1 x.2.1, C.rev x.2.1, x.2.2.rev⟩

theorem cableFlip_involutive : Function.Involutive (C.cableFlip (n := n)) := by
  intro x
  simp [cableFlip,C.near_rev,C.rev_rev _]

variable {V : S → Type}
    {G : (p : S) → Map (V p)}
    {terminal : (p : S) → V p → Option (Fin (a + 3*n))}
    (hp : ∀ p, (G p).Panel (terminal p))

def cableStub (p : S) (ij : Fin 3 × Fin n) : Dart (V p) :=
  ((hp p).root (cableTerm a ij.1 ij.2),0)

theorem cableStub_injective (p : S) : Function.Injective (cableStub hp p) :=
  fun _ _ e => cableTerm_injective a ((hp p).root_injective (congrArg Prod.fst e))

def joinCables : Map (Sigma V) :=
  Map.join G (cableStub hp) (cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    C.cableFlip C.cableFlip_involutive

theorem joinCables_flip_stub (p : S) (i : Fin 3) (j : Fin n) :
    (C.joinCables hp).flip (embedDart p (cableStub hp p (i,j))) =
      embedDart (C.near p i) (cableStub hp (C.near p i) (C.rev i,j.rev)) :=
  join_flip_stub G (cableStub hp) _ _ _ _ ⟨p,i,j⟩

theorem joinCables_flip_other (p : S) (d : Dart (V p))
    (hd : d ∉ Set.range (cableStub hp p)) :
    (C.joinCables hp).flip (embedDart p d) = embedDart p ((G p).flip d) :=
  join_flip_other G (cableStub hp) _ _ _ _ p d hd

theorem joinCables_preconn (hn : 0 < n)
    (conn : ∀ (P : S → Prop) (p : S), P p →
      (∀ q i, P q → P (C.near q i)) → ∀ q, P q) :
    (C.joinCables hp).Preconn := by
  let : ∀ p, Nonempty (V p) := fun p =>
    ⟨(cableStub hp p (0,⟨0,hn⟩)).1⟩
  apply (join_preconn_iff _ _ _ _ _ _ (fun p => (hp p).preconn)).mpr
  intro p
  exact conn _ p .refl fun _ i ih => .tail ih ⟨(i,⟨0,hn⟩),rfl⟩

theorem not_mem_cableStub_iff (p : S) (d : Dart (V p)) :
    d ∉ Set.range (cableStub hp p) ↔
    (d.2 = 0 → ∀ t, terminal p d.1 = some t → t.val < a) := by
  constructor
  · intro hd e t ht
    by_contra! ge
    let u : Fin (3*n) := ⟨t.val - a, by omega⟩
    have : t = Fin.natAdd a u := Fin.ext (Nat.add_sub_of_le ge).symm
    obtain ⟨ij,hij⟩ := finProdFinEquiv.surjective u
    refine hd ⟨ij, Prod.ext ?_ e.symm⟩
    have hroot := (hp p).eq_root ht
    rw [this, ← hij] at hroot
    exact hroot.symm
  · rintro h ⟨ij,rfl⟩
    have := h rfl _ ((hp p).terminal_root _)
    simp [cableTerm] at this

private theorem block_sum (f : Fin (a+3*n) → Plane)
    (pre : ∀ t, t.val < a → f t = 0) (hz : (List.ofFn f).sum = 0) :
    (∑ i : Fin 3, ∑ j : Fin n, (f (cableTerm a i j)).1) = 0 := by
  have first (h : a ≤ a + 3*n) :
      (fun i => f (Fin.castLE h i)) = fun _ => 0 := funext fun i => pre _ i.isLt
  rw [List.ofFn_add,List.sum_append] at hz
  simp only [first,List.ofFn_const,List.sum_replicate,smul_zero,zero_add,List.sum_ofFn] at hz
  have h := congrArg Prod.fst hz
  rw [Prod.fst_sum] at h
  refine (Fintype.sum_prod_type (fun d : Fin 3 × Fin n => (f (cableTerm a d.1 d.2)).1)).symm.trans ?_
  exact (Equiv.sum_comp finProdFinEquiv
    (fun i : Fin (3*n) => (f (Fin.natAdd a i)).1)).trans h

private theorem conservation (mass : S → Fin 3 → ℚ)
    (zero : ∀ p, mass p 1 = 0)
    (flip : ∀ p i, mass (C.near p i) (C.rev i) = -mass p i)
    (sum : ∀ p, ∑ i, mass p i = 0) (p i) : mass p i = 0 := by
  have h := flip p 0
  rw [C.rev_zero,zero] at h
  have h0 : mass p 0 = 0 := neg_eq_zero.mp h.symm
  have h2 := sum p
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h2
  change mass p 0 + (mass p 1 + mass p 2) = 0 at h2
  rw [h0,zero,zero_add,zero_add] at h2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact h0
  · exact zero p
  · exact h2

theorem joinCables_limited [Fintype S] [∀ p, Finite (V p)] {N : ℕ}
    (count : Fintype.card S = N) : (C.joinCables hp).Limited N := by
  let d (p : S) (i : Fin 3) (j : Fin n) :=
    embedDart (V := V) p (cableStub hp p (i,j))
  let e : S ≃ Fin N := Fintype.equivFinOfCardEq count
  let test : (Dart (Sigma V) → ℚ) →ₗ[ℚ] Fin N → ℚ := {
    toFun := fun x k => ∑ j, x (d (e.symm k) 1 j)
    map_add' := by intros; funext; simp [Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [Finset.mul_sum]
  }
  refine ⟨test, ?_⟩
  intro u hu hk
  let row p := u ∘ embedDart p
  let atTerm (p) (t) := row p ((hp p).root t, 0)
  let mass (p i) := ∑ j, (u (d p i j)).1
  let sectionArea (p i) := area (List.ofFn fun j => u (d p i j))
  have reverse (p i j) : u (d (C.near p i) (C.rev i) j.rev) = -u (d p i j) := by
    convert hu.neg (d p i j) (by simp) using 1
    simp [d,C.joinCables_flip_stub]
  have zero (p) : mass p 1 = 0 := by
    have h : mass (e.symm (e p)) 1 = 0 := congrFun hk (e p)
    rwa [e.symm_apply_apply] at h
  have flip (p i) : mass (C.near p i) (C.rev i) = -mass p i := by
    unfold mass
    rw [← Equiv.sum_comp Fin.revPerm (fun j => (u (d (C.near p i) (C.rev i) j)).1)]
    simp only [Fin.revPerm_apply,reverse,Prod.fst_neg,Finset.sum_neg_distrib]
  have pre p t (ht : t.val < a) : atTerm p t = 0 := by
    let port := ((hp p).root t, (0 : Port))
    apply hu.zero (embedDart p port) (by simp)
    have other : port ∉ Set.range (cableStub hp p) := by
      refine (not_mem_cableStub_iff ..).mpr (fun _ t' h => ?_)
      have : t = t' := Option.some.inj (((hp p).terminal_root t).symm.trans h)
      exact this ▸ ht
    rw [C.joinCables_flip_other hp p port other]
    simp [port]
  -- Restrict the closed flow to a single panel, exposing its terminals.
  have localFlow (p) : (G p).Flow (List.ofFn fun t => ((hp p).root t,0)) (row p) := by
    constructor
    · exact fun v => hu.sum ⟨p,v⟩
    · intro port hm
      have other : port ∉ Set.range (cableStub hp p) := by
        rintro ⟨ij,rfl⟩
        exact hm (List.mem_ofFn.mpr ⟨cableTerm a ij.1 ij.2,rfl⟩)
      dsimp only [row,Function.comp_apply]
      rw [← C.joinCables_flip_other hp p port other]
      exact hu.neg _ (by simp)
  have sum (p) : ∑ i, mass p i = 0 := by
    refine block_sum (atTerm p) (pre p) ?_
    have h := (localFlow p).boundary_sum
      (List.nodup_ofFn.mpr (fun _ _ eq => (hp p).root_injective (congrArg Prod.fst eq))) (by simp)
    rw [List.map_ofFn] at h
    exact h
  have panelArea p : totalArea (row p) = ∑ i, sectionArea p i := by
    rw [(hp p).disk _ (localFlow p),List.map_ofFn]
    exact Scale.area_blocks (atTerm p) (pre p) (C.conservation mass zero flip sum p)
  have cancel p i : sectionArea (C.near p i) (C.rev i) = -sectionArea p i :=
    Scale.area_rev_neg _ _ (reverse p i)
  rw [totalArea_sigma]
  change ∑ p, totalArea (row p) = 0
  simp only [panelArea]
  refine (Fintype.sum_prod_type (fun d : S × Fin 3 => sectionArea d.1 d.2)).symm.trans ?_
  -- The involution acts on sites together with directions.
  let perm : Equiv.Perm (S × Fin 3) := ⟨C.mate,C.mate,C.mate_twice,C.mate_twice⟩
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv perm _ _ (fun d => (cancel d.1 d.2).symm)

end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
