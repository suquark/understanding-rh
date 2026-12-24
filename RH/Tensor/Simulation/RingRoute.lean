module
public import RH.Tensor.Simulation.HostNetwork
import RH.Tensor.Planar.DiskCable
import RH.Tactics.Diagonal

/-! Three directed ports per station, in predecessor, successor and flip order. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost

abbrev Site (s : Scale) := s.pid × Fin s.L
abbrev Dir := Fin 3

def rev (d : Dir) : Dir := if d = 0 then 1 else if d = 1 then 0 else 2

def next {n : ℕ} (j : Fin n) : Fin n :=
  ⟨if j.val + 1 = n then 0 else j.val + 1, by split <;> omega⟩

def first (s : Scale) : Fin s.L := ⟨0, s.L_pos⟩

def pred (s : Scale) (v : Site s) : Site s :=
  (if v.2.val = 0 then (Host.site s).symm (Host.prev (Host.site s v.1)) else v.1,
    Host.prev v.2)

def succ (s : Scale) (v : Site s) : Site s :=
  (if v.2.val + 1 = s.L then (Host.site s).symm (next (Host.site s v.1)) else v.1,
    next v.2)

def near (s : Scale) (v : Site s) (d : Dir) : Site s :=
  if d = 0 then pred s v else if d = 1 then succ s v else (s.neighbor v.1 v.2, v.2)

theorem prev_next {n : ℕ} (j : Fin n) : Host.prev (next j) = j := by
  apply Fin.ext
  by_cases hj : j.val + 1 = n
  · simp [Host.prev, next, hj]; omega
  · simp [Host.prev, next, hj]

theorem next_prev {n : ℕ} (j : Fin n) : next (Host.prev j) = j := by
  apply Fin.ext
  simp only [Host.prev, next]
  split_ifs <;> omega

theorem succ_pred (s : Scale) (v : Site s) : succ s (pred s v) = v := by
  have he : (Host.prev v.2).val + 1 = s.L ↔ v.2.val = 0 := by
    simp only [Host.prev]; split <;> omega
  simp only [succ, pred, he, next_prev]
  split <;> simp [next_prev]

theorem pred_succ (s : Scale) (v : Site s) : pred s (succ s v) = v := by
  have he : (next v.2).val = 0 ↔ v.2.val + 1 = s.L := by
    simp only [next]; split <;> omega
  simp only [succ, pred, he, prev_next]
  split <;> simp [prev_next]

theorem dirs (d : Dir) : d = 0 ∨ d = 1 ∨ d = 2 :=
  (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) d

@[simp] theorem rev_rev (d : Dir) : rev (rev d) = d := by
  rcases dirs d with rfl|rfl|rfl <;> rfl

@[simp] theorem near_rev (s : Scale) (v : Site s) (d : Dir) :
    near s (near s v d) (rev d) = v := by
  rcases dirs d with rfl|rfl|rfl
  · exact succ_pred ..
  · exact pred_succ ..
  · change (s.neighbor (s.neighbor v.1 v.2) v.2, v.2) = v
    rw [s.neighbor_neighbor]

theorem near_ne (s : Scale) (v : Site s) (d : Dir) : near s v d ≠ v := by
  have hl : 2 ≤ s.L := by diag_bound s
  rcases dirs d with rfl|rfl|rfl
  · intro e
    have h : (Host.prev v.2).val = v.2.val := congrArg (fun t : Site s => t.2.val) e
    simp only [Host.prev] at h
    split at h <;> omega
  · intro e
    have h : (next v.2).val = v.2.val := congrArg (fun t : Site s => t.2.val) e
    simp only [next] at h
    split at h <;> omega
  · intro e
    have h : s.neighbor v.1 v.2 v.2 = v.1 v.2 := congrArg (fun t : Site s => t.1 v.2) e
    simp [Scale.neighbor] at h

theorem card (s : Scale) : Fintype.card (Site s) = s.N * s.L := by
  simp [Site, Scale.pid, Scale.N]

/-- Equality on the internal predecessor edges identifies all slots at one address. -/
theorem same_address {s : Scale} {α : Type*} (f : Site s → α)
    (h : ∀ v, v.2 ≠ first s → f (pred s v) = f v)
    (v : Site s) : f v = f (v.1, first s) := by
  rcases v with ⟨p, ⟨j, hj⟩⟩
  change f (p, ⟨j,hj⟩) = f (p, first s)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← h _ (by simp [first])]
    exact ih (by omega)

theorem connected_const {s : Scale} {α : Type*} (f : Site s → α)
    (h : ∀ v d, f (near s v d) = f v) (u v) : f u = f v := by
  have a := same_address f (fun r _ => h r 0)
  rw [a u, a v]
  refine s.neighbor_const (fun p => f (p, first s)) ?_ u.1 v.1
  intro p i
  exact ((a (s.neighbor p i, i)).symm.trans (h (p,i) 2)).trans (a (p,i))

theorem conn (s : Scale) (P : Site s → Prop) (p : Site s) (hp : P p)
    (step : ∀ q i, P q → P (near s q i)) (q : Site s) : P q := by
  have e : ∀ v d, P (near s v d) = P v := by
    intro v d
    refine propext ⟨fun h => ?_, step v d⟩
    simpa using step _ (rev d) h
  exact (connected_const P e p q) ▸ hp

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
