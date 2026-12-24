module
public import RH.Tensor.Regroup.History
public import RH.Tensor.Diagonal.MesoSpec
import RH.Tactics.Diagonal
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Sort

/-! The short alphabet contains the projected histories at the cuts.
Volume and counter bounds are controlled at the intermediate scale. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
set_option exponentiation.threshold 5000

variable {M t Q : ℕ} (s : Scale)

theorem rounds_small : 128*roundsBits s.mesoShrink ≤ s.B 5 := by
  have h : 4 * (2 * s.mesoShrink) + 1 ≤ 2 ^ s.B 2 := by diag_bound s
  have pos : 4 * (2 * s.mesoShrink) ≠ 0 :=
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (s.B_pos _))).ne'
  have lim : roundsBits s.mesoShrink ≤ s.B 2 := by
    apply Nat.succ_le_of_lt
    exact lt_of_not_ge (fun bad => (Nat.not_lt.mpr ((Nat.le_log2 pos).mp bad)) h)
  exact (Nat.mul_le_mul_left 128 lim).trans (by diag_bound s)

theorem load_small {k : ℕ} (hk : 0 < k) :
    2*s.mesoShrink ≤ k * (2^s.B 115) :=
  le_trans (show 2*s.mesoShrink ≤ 2^s.B 115 by diag_bound s)
    (Nat.le_mul_of_pos_left _ hk)

theorem history_small (hm : M ≤ 2^s.B 120) (ht : t ≤ s.B 5)
    (hq : Q ≤ 2^s.B 115) : Nat.card (History M t Q) ≤ 2^s.B 130 := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.card_fin,Nat.card_fin]
  diag_bound s [hm,ht,hq]

theorem item_small (hm : M ≤ 2^s.B 120) (ht : t ≤ s.B 5) :
    Nat.card (Item M t) ≤ 2^s.B 130 := by
  rw [Nat.card_prod,Nat.card_fin]
  refine (Nat.mul_le_mul_left _ (stored M t)).trans ?_
  unfold Round.expn
  diag_bound s [hm,ht]

theorem packet_small (hm : M ≤ 2^s.B 120) (ht : t ≤ s.B 5)
    (hq : Q ≤ 2^s.B 115) : Nat.card (Packet M t Q) ≤ 2^s.B 145 := by
  have hi := item_small s hm ht
  have hh := history_small s hm ht hq
  have left : Nat.card (Item M t × Port) ≤ 2^s.B 131 := by
    rw [Nat.card_prod,Nat.card_fin]
    diag_bound s [hi]
  have peer : Nat.card (Peer M t Q) ≤ 2^s.B 132 := by
    rw [Nat.card_sum]
    exact (Nat.add_le_add left hh).trans (by diag_bound s)
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin]
  exact (Nat.mul_le_mul hi (Nat.pow_le_pow_left peer 4)).trans (by diag_bound s)

theorem packet_card (hm : M ≤ 2^s.B 120) :
    Nat.card (Packet M (128*roundsBits s.mesoShrink) (2*s.mesoShrink)) ≤ 2^s.B 145 :=
  packet_small s hm (rounds_small s) (by diag_bound s)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! A site is the high digit. The within-site record number is unchanged.
The order on the packed numbers is the order of sites followed by the
order of records at that site. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
open Function
variable {k P t : ℕ} (B : ℕ) (e : Fin k ↪o Fin P)

private theorem first_lt {x y : Fin k} {a b : Fin B} (h : x < y) :
    finProdFinEquiv (x,a) < finProdFinEquiv (y,b) := by
  have m := Nat.mul_le_mul_left B (show x.val+1 ≤ y.val from h)
  rw [Nat.mul_succ] at m
  change a.val + B*x.val < b.val + B*y.val
  omega

def liftName : Fin (k*B) ↪o Fin (P*B) :=
  .ofStrictMono (fun x => finProdFinEquiv
    (e (finProdFinEquiv.symm x).1,(finProdFinEquiv.symm x).2)) (by
    intro u v h
    obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective v
    simp only [Equiv.symm_apply_apply]
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact first_lt B (e.strictMono hij)
    · change a.val + B*i.val < b.val + B*i.val at h
      change a.val + B*(e i).val < b.val + B*(e i).val
      exact Nat.add_lt_add_right (Nat.lt_of_add_lt_add_right h) _
    · exact (h.not_ge (first_lt B hji).le).elim)

@[simp] theorem liftName_pair (i : Fin k) (a : Fin B) :
    liftName B e (finProdFinEquiv (i,a)) = finProdFinEquiv (e i,a) := by
  change finProdFinEquiv (e (finProdFinEquiv.symm _).1,(finProdFinEquiv.symm _).2) = _
  rw [Equiv.symm_apply_apply]

theorem unpack (x : Fin (k*B)) :
    finProdFinEquiv.symm (liftName B e x) =
      (e (finProdFinEquiv.symm x).1,(finProdFinEquiv.symm x).2) :=
  finProdFinEquiv.symm_apply_apply _

@[simp] theorem high (x : Fin (k*B)) :
    (finProdFinEquiv.symm (liftName B e x)).1 = e (finProdFinEquiv.symm x).1 :=
  congrArg Prod.fst (unpack B e x)

@[simp] theorem low (x : Fin (k*B)) :
    (finProdFinEquiv.symm (liftName B e x)).2 = (finProdFinEquiv.symm x).2 :=
  congrArg Prod.snd (unpack B e x)

theorem in_range (y : Fin (P*B)) :
    y ∈ Set.range (liftName B e) ↔ (finProdFinEquiv.symm y).1 ∈ Set.range e := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(high B e x).symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨finProdFinEquiv (i,(finProdFinEquiv.symm y).2), by
      rw [liftName_pair,hi,Prod.mk.eta,Equiv.apply_symm_apply]⟩

theorem in_range_pair (i : Fin P) (a : Fin B) :
    finProdFinEquiv (i,a) ∈ Set.range (liftName B e) ↔ i ∈ Set.range e := by
  rw [in_range,Equiv.symm_apply_apply]

set_option exponentiation.threshold 5000 in
theorem names_small (s : Scale) (h : k ≤ s.B (10^960)) :
    k * (2^s.B 115) ≤ 2^s.B 120 := by diag_bound s [h]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end

/-! Each block uses just an initial segment of the common rank field.
Unused ranks receive strictly increasing artificial site names beyond
all actual sites. The empty dictionary uses the same encoding. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
variable {k m N : ℕ}

def padSite (e : Fin k ↪o Fin N) (i : Fin m) : Fin (N+m) :=
  if h : i.val < k then (e ⟨i.val,h⟩).castAdd m else ⟨N+(i.val-k),by omega⟩

def padOrder (e : Fin k ↪o Fin N) (_h : k ≤ m) : Fin m ↪o Fin (N+m) :=
  .ofStrictMono (padSite e) (by
      intro i j h
      have less : i.val < j.val := h
      unfold padSite
      split_ifs with hi hj hj
      · exact e.strictMono (show (⟨i.val,hi⟩ : Fin k) < ⟨j.val,hj⟩ from less)
      · exact (e ⟨i.val,hi⟩).isLt.trans_le (Nat.le_add_right _ _)
      · omega
      · change N+(i.val-k) < N+(j.val-k)
        omega)

theorem padOrder_lt (e : Fin k ↪o Fin N) (h : k ≤ m)
    (i : Fin m) (hi : i.val < k) :
    padOrder e h i = (e ⟨i.val,hi⟩).castAdd m := by
  change padSite e i = _
  rw [padSite,dite_eq_left hi]

@[simp] theorem padOrder_front (e : Fin k ↪o Fin N) (h : k ≤ m)
    (i : Fin k) : padOrder e h (i.castLE h) = (e i).castAdd m :=
  padOrder_lt e h _ i.isLt

theorem padOrder_back (e : Fin k ↪o Fin N) (h : k ≤ m)
    (i : Fin m) (hi : k ≤ i.val) :
    (padOrder e h i).val = N+(i.val-k) := by
  change (padSite e i).val = _
  rw [padSite,dite_eq_right hi.not_gt]

theorem padOrder_real (e : Fin k ↪o Fin N) (h : k ≤ m) (i : Fin m) :
    (padOrder e h i).val < N ↔ i.val < k := by
  by_cases a : i.val < k
  · rw [padOrder_lt e h i a]
    exact ⟨fun _ => a,fun _ => (e _).isLt⟩
  · rw [padOrder_back e h i (by omega)]
    omega

theorem padOrder_range (e : Fin k ↪o Fin N) (h : k ≤ m) (i : Fin N) :
    i.castAdd m ∈ Set.range (padOrder e h) ↔ i ∈ Set.range e := by
  constructor
  · rintro ⟨a,ha⟩
    have bound : a.val < k := (padOrder_real e h a).mp (by rw [ha]; exact i.isLt)
    rw [padOrder_lt e h a bound] at ha
    exact ⟨⟨_,bound⟩,Fin.ext (congrArg (@Fin.val (N+m)) ha)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,padOrder_front e h a⟩

set_option exponentiation.threshold 5000 in
theorem padded_names (s : Scale) :
    (s.B (10^951)+1) * 2^s.B 115 ≤ 2^s.B 120 :=
  names_small s (by diag_bound s)

set_option exponentiation.threshold 5000 in
theorem padded_card (s : Scale) :
    Nat.card (Packet ((s.B (10^951)+1)*2^s.B 115) (128*roundsBits s.mesoShrink)
      (2*s.mesoShrink)) ≤ 2^s.B 145 :=
  packet_card s (padded_names s)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep
end
end
