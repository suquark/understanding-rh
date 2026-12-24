-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Tensor.Planar.DiskPanel
import all RH.Tensor.Planar.DiskPanel
public import RH.Tensor.Planar.DiskRouting
public import RH.Tensor.Planar.DiskCable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sigma
public import Mathlib.Basic.Finite.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
open scoped Classical
open Module

variable {V I : Type} {G : Map V}
private def extendPlane (S : V → Prop) (u : Dart (Subtype S) → Plane) (d : Dart V) : Plane :=
  if h : S d.1 then u (⟨d.1,h⟩,d.2) else 0

private theorem extendFlow {S : V → Prop} {u : Dart (Subtype S) → Plane}
    (hu : (G.induce S).Flow [] u) : G.Flow [] (extendPlane S u) := by
  constructor
  · intro v
    by_cases h : S v
    · simpa [extendPlane,h] using hu.sum ⟨v,h⟩
    · simp [extendPlane,h]
  intro d _
  by_cases h : S d.1
  · let z : Dart (Subtype S) := (⟨d.1,h⟩,d.2)
    by_cases t : S (G.flip d).1
    · have hu' := hu.neg z (by simp)
      rw [G.induce_flip_of_pos S z t] at hu'
      simpa [extendPlane,h,t,z] using hu'
    · have hu' := hu.zero z (by simp) (G.induce_flip_of_neg S z t)
      simp [extendPlane,h,t,← show z=(⟨d.1,h⟩,d.2) from rfl,hu']
  · by_cases t : S (G.flip d).1
    · let z : Dart (Subtype S) := (⟨(G.flip d).1,t⟩,(G.flip d).2)
      have hu' := hu.zero z (by simp) (G.induce_flip_of_neg S z (by simpa [z] using h))
      simp [extendPlane,h,t,← show z=(⟨(G.flip d).1,t⟩,(G.flip d).2) from rfl,hu']
    · simp [extendPlane,t,h]

private theorem extendTotal [Finite V] (S : V → Prop) (u : Dart (Subtype S) → Plane) :
    totalArea (extendPlane S u) = totalArea u := by
  let := Fintype.ofFinite V
  simp only [totalArea, finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_subtype_add_sum_subtype S]
  have hz (v : {v // ¬ S v}) : vertexArea (extendPlane S u) v.1 = 0 := by
    simp [vertexArea,extendPlane,v.2]
  simp only [hz, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun w _ => by simp [vertexArea,extendPlane,w.2]

private theorem sparsePair (I : Type) [Fintype I] {k : ℕ} [Finite V] (hl : G.Limited k)
    (u : I → Dart V → Plane) (hf : ∀ i, G.Flow [] (u i))
    (ha : ∀ i, totalArea (u i) ≠ 0)
    (hs : ∀ i j, i ≠ j → ∀ v, (∀ a, u i (v,a) = 0) ∨ (∀ a, u j (v,a) = 0)) :
    Fintype.card I ≤ k := by
  let := Fintype.ofFinite V
  obtain ⟨test,ht⟩ := hl
  let col (i : I) (d : Dart V) := (u i d).1
  let A : (I → ℚ) →ₗ[ℚ] Dart V → ℚ :=
    { toFun := fun c d => ∑ i, c i * col i d
      map_add' := fun c b => by ext; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun a c => by ext; simp [mul_assoc,Finset.mul_sum] }
  have inj : Function.Injective (test.comp A) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext i
    let y (d : Dart V) := (u i d).2
    have hx : G.Flow [] (A c) := by
      constructor
      · intro v
        change (∑ a, ∑ j, c j * col j (v,a)) = 0
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ => by
          rw [← Finset.mul_sum]
          have f : ∑ a, col j (v,a) = 0 := by
            simpa [col,Prod.fst_sum] using congrArg Prod.fst ((hf j).sum v)
          rw [f, mul_zero]
      · intro d hd
        simp only [A, LinearMap.coe_mk, AddHom.coe_mk, col,
          fun j => (hf j).neg d hd, Prod.fst_neg, mul_neg, Finset.sum_neg_distrib]
    have hy : G.Flow [] y :=
      ⟨fun v => by simpa [y,Prod.snd_sum] using congrArg Prod.snd ((hf i).sum v),
       fun d hd => by simp [y,(hf i).neg d hd]⟩
    let z := pair (A c) y
    have hv (v : V) : vertexArea z v = c i * vertexArea (u i) v := by
      by_cases q : ∀ a, u i (v,a) = 0
      · simp [z,pair,y,q,vertexArea,area_cons,wedge]
      · have only (a) : A c (v,a) = c i * (u i (v,a)).1 := by
          change (∑ j, c j * col j (v,a)) = _
          refine (Finset.sum_eq_single i ?_ (by simp)).trans rfl
          intro j _ ne
          simp [col,(hs i j ne.symm v).resolve_left q a]
        simp [z,pair,y,only,vertexArea,area_cons,wedge]
        ring
    have hzero : totalArea z = 0 := ht z (hx.pair hy) hc
    rw [totalArea,finsum_eq_sum_of_fintype] at hzero
    simp only [hv,← Finset.mul_sum] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right (by simpa [totalArea,finsum_eq_sum_of_fintype] using ha i)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

public theorem Limited.nondisk_parts [Finite V] [Finite I] {k : ℕ}
    (hl : G.Limited k) (p : V → I) :
    Nat.card {i : I // ¬(G.induce (p · = i)).Disk []} ≤ k := by
  let Bad := {i : I // ¬(G.induce (p · = i)).Disk []}
  let := Fintype.ofFinite Bad
  have witness (i : Bad) : ∃ u, (G.induce (p · = i.val)).Flow [] u ∧ totalArea u ≠ 0 := by
    have h := i.property
    simp [Disk] at h
    exact h
  choose u flow ne using witness
  let x (i : Bad) := extendPlane (p · = i.val) (u i)
  change Nat.card Bad ≤ k
  rw [Nat.card_eq_fintype_card]
  refine sparsePair Bad hl x (fun i => extendFlow (flow i))
    (fun i => by rw [show x i = _ from rfl,extendTotal]; exact ne i) ?_
  intro i j nij v
  by_cases h : p v = i.val
  · have h' : p v ≠ j.val := fun e => nij (Subtype.ext (h.symm.trans e))
    exact Or.inr fun a => by simp [x,extendPlane,h']
  · exact Or.inl fun a => by simp [x,extendPlane,h]

public theorem closed_panel_iff [Finite V] (t : V → Option (Fin 1)) (h : G.Preconn)
    (r : ∃! v, t v = some 0) (hst : ∀ v, t v ≠ none → G.flip (v,0) = (v,0)) :
    G.Panel t ↔ G.Disk [] := by
  refine ⟨fun hp => hp.closed,fun d => ⟨h,fun i => by rw [Subsingleton.elim i 0]; exact r, ?_,d⟩⟩
  intro v i hi
  change t v = some i at hi
  refine ⟨?_,fun j hj => by omega,fun j hj => by omega⟩
  rw [env_nbr,hst _ (by simp [hi])]
  exact Prod.ext hi rfl

public theorem Limited.nondisk_vertices [Finite V] [Finite I] {k : ℕ}
    (hl : G.Limited k) (p : V → I) (K : ℕ)
    (small : ∀ i, Nat.card {v // p v = i} ≤ K) :
    Nat.card {v : V // ¬(G.induce (p · = p v)).Disk []} ≤ k * K := by
  let Bad := {i : I // ¬(G.induce (p · = i)).Disk []}
  let := Fintype.ofFinite Bad
  let pack (v : {v : V // ¬(G.induce (p · = p v)).Disk []}) :
      Σ i : Bad, {x // p x = i.val} := ⟨⟨p v.val,v.property⟩,v.val,rfl⟩
  have inj : Function.Injective pack := fun x y h =>
    Subtype.ext (congrArg (fun a => a.2.val) h)
  refine (Nat.card_le_card_of_injective pack inj).trans ?_
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum fun i _ => small i.val).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ (hl.nondisk_parts p)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

end

/-!
A single offset k is used throughout a connected part. Old port k becomes
port zero. Both ends of every edge are reindexed, including the reciprocal
port number stored in a local record. The vertices themselves do not move.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {V α : Type}

/-- Relabel the old port p by p-k. -/
def turnDart (k : Port) (d : Dart V) : Dart V := (d.1, d.2 - k)

@[simp] theorem turnDart_neg (k : Port) (d : Dart V) :
    turnDart (-k) (turnDart k d) = d := by simp [turnDart]

@[simp] theorem turnDart_neg' (k : Port) (d : Dart V) :
    turnDart k (turnDart (-k) d) = d := by simp [turnDart]

/-- At the new port p look up old port p+k, then translate the peer's
port as well. The resulting test uses exactly the old neighbourhood. -/
def Env.turn (e : Env α) (k : Port) : Env α :=
  ⟨e.self, fun i => turnDart k (e.nbr (i+k))⟩

@[simp] theorem Env.turn_neg (e : Env α) (k : Port) : (e.turn k).turn (-k) = e := by
  ext i <;> simp [Env.turn,turnDart]

namespace Map

def turn (G : Map V) (k : Port) : Map V where
  flip d := turnDart k (G.flip (turnDart (-k) d))
  involutive d := by simp

variable (G : Map V) (k : Port)

theorem turn_flip (d : Dart V) :
    (G.turn k).flip d = turnDart k (G.flip (d.1,d.2+k)) := by
  simp [turn,turnDart]

theorem turn_flip_apply (d : Dart V) :
    (G.turn k).flip (turnDart k d) = turnDart k (G.flip d) := by simp [turn]

@[simp] theorem turn_neg : (G.turn k).turn (-k) = G := by
  apply Map.ext
  funext d
  simp [turn]

theorem turn_env (f : V → α) (v : V) :
    (G.turn k).env f v = (G.env f v).turn k := by
  ext p <;> simp [Env.turn,turnDart,turn_flip]

theorem turn_stub (v : V) : (G.turn k).flip (v,0) = (v,0) ↔ G.flip (v,k) = (v,k) := by
  have inj : Function.Injective (turnDart (V := V) k) :=
    Function.LeftInverse.injective (turnDart_neg k)
  rw [← inj.eq_iff (a := G.flip (v,k)) (b := (v,k)), ← turn_flip_apply]
  simp [turnDart]

theorem Preconn.turn {G : Map V} (h : G.Preconn) (k : Port) : (G.turn k).Preconn := by
  intro x y
  refine (h x y).map id ?_
  intro d
  have e := (G.turn k).reach_flip (turnDart k d)
  rw [turn_flip_apply] at e
  exact e

theorem turn_preconn_iff : (G.turn k).Preconn ↔ G.Preconn :=
  ⟨fun h => by simpa using h.turn (-k), fun h => h.turn k⟩

/-- Pulling a flow back to the old port numbering only permutes the
four summands at each vertex. -/
theorem Flow.turn {A : Type} [AddCommGroup A] {G : Map V} {k : Port}
    {u : Dart V → A} (h : (G.turn k).Flow [] u) :
    G.Flow [] (u ∘ turnDart k) := by
  constructor
  · intro v
    simp only [Function.comp_apply,turnDart,sub_eq_add_neg]
    exact (Equiv.sum_comp (Equiv.addRight (-k)) (fun p => u (v,p))).trans (h.sum v)
  · intro d _
    simp only [Function.comp_apply, ← turn_flip_apply]
    exact h.neg _ (by simp)

private theorem area_reindex (f : Port → Plane) (h : ∑ i, f i = 0) (k : Port) :
    area [f (0-k),f (1-k),f (2-k),f (3-k)] = area [f 0,f 1,f 2,f 3] := by
  have h' : f 0 + f 1 + f 2 + f 3 = 0 := by
    simpa [Port, Fin.sum_univ_succ, add_assoc] using h
  fin_cases k
  · rfl
  · exact (area_cycle [f 0,f 1,f 2] [f 3] (by simpa [add_assoc] using h')).symm
  · exact (area_cycle [f 0,f 1] [f 2,f 3] (by simpa [add_assoc] using h')).symm
  · exact (area_cycle [f 0] [f 1,f 2,f 3] (by simpa [add_assoc] using h')).symm

theorem Disk.turn {G : Map V} (h : G.Disk []) (k : Port) : (G.turn k).Disk [] := by
  intro u hu
  have he : vertexArea (u ∘ turnDart k) = vertexArea u :=
    funext fun v => area_reindex (fun p => u (v,p)) (hu.sum v) k
  have hd := h _ hu.turn
  unfold totalArea at hd ⊢
  rw [he] at hd
  exact hd

theorem turn_disk_iff : (G.turn k).Disk [] ↔ G.Disk [] :=
  ⟨fun h => by simpa using h.turn (-k), fun h => h.turn k⟩

/-- The chosen terminal is a cut port in the original numbering. -/
theorem turn_panel_iff [Finite V] (t : V → Option (Fin 1)) (h : G.Preconn)
    (r : ∃! v, t v = some 0) (hst : ∀ v, t v ≠ none → G.flip (v,k) = (v,k)) :
    (G.turn k).Panel t ↔ G.Disk [] :=
  (closed_panel_iff t (h.turn k) r (fun v ht => (G.turn_stub k v).mpr (hst v ht))).trans
    (G.turn_disk_iff k)

end Map

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

/-!
With a single marked terminal all non-root acceptance conditions are
vacuous. The Euler sum already in the checker is therefore sufficient.
One bit, checked at the root and equal across every edge, records failure
everywhere. Both outcomes have exactly one labelling.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.RootCheck
open scoped Classical
open PanelChecker

public abbrev Label (M : ℕ) := PanelChecker.Label M 1 × Bool
variable {V : Type} {M : ℕ}

public def test (e : Env (Option (Fin 1) × Label M)) : Prop :=
  let p := e.map (fun x => (x.1,x.2.1))
  FillTree (M := M) p ∧
    (∀ i, e.self.2.2 = (e.nbr i).1.2.2) ∧
    (e.self.1 = some 0 → (e.self.2.2 = false ↔ AcceptTree (M := M) p))

@[expose] public def Valid (G : Map V) (t : V → Option (Fin 1)) (c : V → Label M) : Prop :=
  ∀ v, test (G.env (fun u => (t u,c u)) v)

private theorem off_root (e : Env (Option (Fin 1) × Packed M 1)) (he : e.self.1 ≠ some 0) :
    AcceptTree e := by
  have ht : e.self.1 = none := by
    cases h : e.self.1 with
    | none => rfl
    | some i => exact False.elim (he (h.trans (congrArg some (Subsingleton.elim i 0))))
  simp [AcceptTree, Map.PathTest,root,ht]

variable {G : Map V} {t : V → Option (Fin 1)} {c : V → Label M}

private theorem fill (hc : Valid G t c) :
    ∀ v, FillTree (loc G t (M := M) (fun u => (c u).1) v) :=
  fun v => (hc v).1

public theorem constant (hc : Valid G t c) (h : G.Preconn) (v w : V) :
    (c v).2 = (c w).2 :=
  (h v w).const (fun x => (c x).2) (fun d => (hc d.1).2.1 d.2)

variable [Finite V]

public theorem sound (hc : Valid G t c) (h : G.Preconn)
    (r : ∃! v, t v = some 0) (v : V) :
    (c v).2 = false ↔ G.Panel t := by
  let := Fintype.ofFinite V
  rw [(sound_tree G t r _ (fill hc)).1]
  constructor
  · intro good w
    by_cases he : t w = some 0
    · exact ((hc w).2.2 he).mp ((constant hc h w v).trans good)
    · exact off_root _ he
  · intro accepted
    obtain ⟨w,hw⟩ := r.exists
    exact (constant hc h v w).trans (((hc w).2.2 hw).mpr (accepted w))

public theorem bad_iff (hc : Valid G t c) (h : G.Preconn)
    (r : ∃! v, t v = some 0) (hs : ∀ v, t v ≠ none → G.flip (v,0) = (v,0)) (v : V) :
    (c v).2 = true ↔ ¬ G.Disk [] := by
  rw [← closed_panel_iff t h r hs, ← sound hc h r v]
  cases (c v).2 <;> simp

public theorem unique (M : ℕ) (G : Map V) (t : V → Option (Fin 1)) (h : G.Preconn)
    (r : ∃! v, t v = some 0) (hn : Nat.card V ≤ M) :
    ∃! c : V → Label M, Valid G t c := by
  let := Fintype.ofFinite V
  obtain ⟨z,hz,uz⟩ := unique_tree G t r hn h
  let b := decide (¬ G.Panel t)
  let d := fun v => (z v, b)
  have ok : Valid G t d := by
    intro v
    refine ⟨hz v,fun _ => rfl,?_⟩
    intro hv
    have e : (G.Panel t ↔ AcceptTree (loc G t z v)) := by
      rw [(sound_tree G t r z hz).1]
      refine ⟨fun h => h v,fun a w => ?_⟩
      by_cases hw : t w = some 0
      · rw [r.unique hw hv]
        exact a
      · exact off_root _ hw
    change b = false ↔ AcceptTree (loc G t z v)
    simpa [b] using e
  refine ⟨d,ok,?_⟩
  intro c hc
  have eq := uz _ (fill hc)
  funext v
  refine Prod.ext (congrFun eq v) ?_
  have hb := (sound hc h r v).trans (sound ok h r v).symm
  cases h₁ : (c v).2 <;> cases h₂ : (d v).2 <;> simp [h₁,h₂] at hb ⊢

/-- A failed disk test still leaves unique vertex names. -/
public theorem names_size (hc : Valid G t c) (r : ∃! v, t v = some 0) :
    Function.Injective (fun v => PanelChecker.name (c v).1) ∧ Nat.card V ≤ M := by
  let := Fintype.ofFinite V
  exact (sound_tree G t r _ (fill hc)).2

omit [Finite V] in
public theorem turned_iff (k : Port) :
    Valid (G.turn k) t c ↔ ∀ v, test ((G.env (fun u => (t u,c u)) v).turn k) := by
  simp only [Valid,turn_env]

public theorem rotated_bad (k : Port)
    (hc : ∀ v, test ((G.env (fun u => (t u,c u)) v).turn k))
    (h : G.Preconn) (r : ∃! v, t v = some 0) (hs : ∀ v, t v ≠ none → G.flip (v,k) = (v,k))
    (v : V) : (c v).2 = true ↔ ¬ G.Disk [] := by
  rw [← G.turn_disk_iff k]
  exact bad_iff ((turned_iff k).mpr hc) (h.turn k) r (fun x hx => (G.turn_stub k x).mpr (hs x hx)) v

public theorem card : Nat.card (Label M) ≤ (M+1+2)^45 * 2 := by
  rw [Label,Nat.card_prod,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
  exact Nat.mul_le_mul_right _ PanelChecker.card

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.RootCheck
end
