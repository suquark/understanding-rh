module
public import RH.Primes.Bands.Scale
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Real Set

namespace DilationGrid
noncomputable section
def small (L : ℕ) : ℝ := 1 / (2 * (L:ℝ))
def ray (b L k : ℕ) : ℝ × ℝ :=
  let x := (k:ℝ) / ((b:ℝ) * L)
  (x, (1 + 1 / (L:ℝ)) * x)

/-- Starting from the left endpoint 1/b, use the first integer numerator
strictly after the previous ray. -/
def marks (L : ℕ) : ℕ → ℕ
  | 0 => L
  | n+1 => marks L n + marks L n / L + 1

private lemma strictMarks (L : ℕ) : StrictMono (marks L) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [marks]
  exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

private lemma mark_le (L n : ℕ) : L ≤ marks L n :=
  (strictMarks L).monotone (Nat.zero_le n)

/-- Fixed list for all bands at these parameters. Endpoints may be tested by
cross-multiplication with b*L². -/
def ladder (b L : ℕ) : Finset (ℝ × ℝ) :=
  ((Finset.range (b^2*L+1)).filter (fun n =>
    marks L n ≤ b^2*L ∧ (ray b L (marks L n)).2 ≤ b)).image (fun n => ray b L (marks L n))

private lemma mem_ladder {b L : ℕ} {z : ℝ × ℝ} :
    z ∈ ladder b L ↔ ∃ n, marks L n ≤ b^2*L ∧ z.2 ≤ b ∧ z = ray b L (marks L n) := by
  simp only [ladder, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨n,⟨_,hk,hu⟩,rfl⟩
    exact ⟨n,hk,hu,rfl⟩
  · rintro ⟨n,hk,hu,rfl⟩
    exact ⟨n,⟨Nat.lt_succ_of_le (((strictMarks L).id_le n).trans hk),hk,hu⟩,rfl⟩

structure Test (b m L : ℕ) (G : Band) : Prop where
  subset : G.carrier ⊆ Icc (1 / (b:ℝ)) b
  many : Nat.log 2 m ≤ L * G.card
  few : G.card ≤ L * Nat.log 2 m
  fixed : G.intervals ⊆ ladder b L

theorem Test.onGrid {b m L : ℕ} {G : Band} (h : Test b m L G) (z) (hz : z ∈ G.intervals) :
    ∃ k ≤ b^2*L, z = ray b L k := by
  obtain ⟨n,hk,_,rfl⟩ := mem_ladder.mp (h.fixed hz)
  exact ⟨_,hk,rfl⟩

variable {b m L : ℕ}

private lemma log_bounds (hm : 2 ≤ m) :
    (Nat.log 2 m : ℝ) / 2 ≤ log m ∧ log m ≤ 2 * (Nat.log 2 m : ℝ) := by
  have hi : 1 ≤ (Nat.log 2 m : ℝ) := by
    exact_mod_cast (Nat.log_pos (by decide : 1 < 2) hm)
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h₁ : (2:ℝ)^(Nat.log 2 m) ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  have h₂ : (m:ℝ) < (2:ℝ)^(Nat.log 2 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hlow : 1/2 ≤ log 2 := by
    norm_num at *
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · refine le_trans ?_ (log_le_log (by positivity) h₁)
    rw [log_pow]
    nlinarith
  · refine le_trans (log_le_log hn h₂.le) ?_
    rw [log_pow]
    push_cast
    nlinarith

private lemma ray_width (hL : 0 < L) {x : ℝ} (hx : 0 < x) :
    small L ≤ log ((1+1/(L:ℝ))*x) - log x := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  have he : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  rw [log_mul (by positivity) hx.ne', add_sub_cancel_right]
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
  unfold small
  field_simp
  nlinarith

theorem Test.regular {G : Band} (h : Test b m L G) (hm : 2 ≤ m) (hL : 0 < L) :
    RegularH b m (small L) G := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  obtain ⟨h₁,h₂⟩ := log_bounds hm
  refine ⟨h.subset, ?_, ?_, ?_⟩
  · have hs : (Nat.log 2 m : ℝ) ≤ (L:ℝ) * G.card := by exact_mod_cast h.many
    unfold small
    field_simp
    linarith
  · have hs : (G.card : ℝ) ≤ (L:ℝ) * (Nat.log 2 m : ℝ) := by exact_mod_cast h.few
    unfold small
    rw [one_div, inv_inv]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hp.le]
  · intro z hz
    have hv := G.pos z hz
    obtain ⟨k,_,rfl⟩ := h.onGrid z hz
    exact ray_width hL hv

private lemma spacing (hL : 0 < L) (n : ℕ) :
    (1+1/(L:ℝ)) * marks L n < (marks L (n+1):ℝ) ∧
    (marks L (n+1):ℝ) ≤ (1+2/(L:ℝ)) * marks L n := by
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  have low : (marks L n:ℝ) < (L:ℝ)*((marks L n / L:ℕ) + (1:ℝ)) := by
    norm_cast
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div (marks L n) L
    have := Nat.mod_lt (marks L n) hL
    omega
  have high : (L:ℝ)*((marks L n / L:ℕ) : ℝ) ≤ (marks L n:ℝ) := by
    exact_mod_cast Nat.mul_div_le (marks L n) L
  have hl : (L:ℝ) ≤ marks L n := by exact_mod_cast mark_le L n
  rw [marks]
  push_cast
  constructor <;> field_simp <;> nlinarith

private lemma inside (hb : 0 < b) (hL : 0 < L) {x y : ℝ}
    (hx : 1/(b:ℝ) ≤ x) (hy : y ≤ b) (hxy : x < y)
    (hw : 4/(L:ℝ) ≤ log y - log x) :
    ∃ z ∈ ladder b L, x ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ y := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  have xp := lt_of_lt_of_le (by positivity) hx
  have yp := xp.trans hxy
  have ex : ∃ i, x ≤ (marks L i:ℝ) / ((b:ℝ)*L) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (x*((b:ℝ)*L))
    exact ⟨n,(le_div_iff₀ (by positivity)).mpr
      (hn.le.trans (by exact_mod_cast (strictMarks L).id_le n))⟩
  let i := Nat.find ex
  let k := marks L i
  have low : x ≤ (k:ℝ) / ((b:ℝ)*L) := Nat.find_spec ex
  have top : (k:ℝ) / ((b:ℝ)*L) ≤ (1+2/(L:ℝ))*x := by
    have hx' : x ≤ (1+2/(L:ℝ))*x := le_mul_of_one_le_left xp.le (le_add_of_nonneg_right (by positivity))
    cases he : i with
    | zero =>
      dsimp only [k]
      rw [he,marks]
      exact le_trans (by field_simp; simpa [mul_comm] using (div_le_iff₀ bp).mp hx : (L:ℝ)/((b:ℝ)*L) ≤ x) hx'
    | succ n =>
      have prev : (marks L n:ℝ) / ((b:ℝ)*L) < x :=
        lt_of_not_ge (Nat.find_min ex (show n < i by omega))
      dsimp only [k]
      rw [he]
      exact (div_le_div_of_nonneg_right (spacing hL n).2 (by positivity)).trans
        (by rw [mul_div_assoc]; gcongr)
  have hlo : (1+1/(L:ℝ)) * ((1+2/(L:ℝ))*x) ≤ y := by
    rw [← log_le_log_iff (by positivity) yp,log_mul (by positivity) (by positivity),
      log_mul (by positivity) xp.ne']
    linarith [log_le_sub_one_of_pos (show 0 < 1+1/(L:ℝ) by positivity),
      log_le_sub_one_of_pos (show 0 < 1+2/(L:ℝ) by positivity),
      show 0 < 1/(L:ℝ) by positivity,
      show 4/(L:ℝ) = 1/(L:ℝ) + 2/(L:ℝ) + 1/(L:ℝ) by ring]
  have hU := (mul_le_mul_of_nonneg_left top (show 0 ≤ 1+1/(L:ℝ) by positivity)).trans hlo
  have hlt : (k:ℝ) / ((b:ℝ)*L) < (1+1/(L:ℝ))*((k:ℝ)/((b:ℝ)*L)) :=
    lt_mul_of_one_lt_left (xp.trans_le low) (by simp [lp])
  have hk : (k:ℝ) ≤ (b:ℝ)^2*L := by
    have h := (div_le_iff₀ (by positivity : (0:ℝ)<b*L)).mp ((hlt.le.trans hU).trans hy)
    nlinarith
  exact ⟨ray b L k,mem_ladder.mpr ⟨i,by exact_mod_cast hk,hU.trans hy,rfl⟩,low,hlt,hU⟩

/-- Every regular band contains a band of the same cardinality from
a finite list fixed by b, m and L. -/
theorem thin (hb : 0 < b) (hm : 2 ≤ m) (hL : 0 < L)
    {c : ℝ} (hc : 4/(L:ℝ) ≤ c) {H : Band} (hH : RegularH b m c H) :
    ∃ G : Band, Test b m L G ∧ G.carrier ⊆ H.carrier ∧ G.card = H.card := by
  classical
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  have cp : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hpick (i : ↥H.intervals) :
      ∃ z ∈ ladder b L, i.val.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ i.val.2 := by
    have hh := H.lt i.val i.property
    have lo : i.val.1 ∈ H.carrier := H.interval_subset i.property (left_mem_Icc.mpr hh.le)
    have hi : i.val.2 ∈ H.carrier := H.interval_subset i.property (right_mem_Icc.mpr hh.le)
    exact inside hb hL (hH.subset lo).1 (hH.subset hi).2 hh
      (hc.trans (hH.length _ i.property))
  choose p hk using hpick
  have hl (i : ↥H.intervals) : i.val.1 ≤ (p i).1 := (hk i).2.1
  have ht (i : ↥H.intervals) : (p i).1 < (p i).2 := (hk i).2.2.1
  have hu (i : ↥H.intervals) : (p i).2 ≤ i.val.2 := (hk i).2.2.2
  have hs {i j : ↥H.intervals} (hne : i ≠ j) :
      (p i).2 ≤ (p j).1 ∨ (p j).2 ≤ (p i).1 := by
    exact (H.separated _ i.property _ j.property (fun h => hne (Subtype.ext h))).imp
      (fun h => (hu i).trans (h.trans (hl j))) (fun h => (hu j).trans (h.trans (hl i)))
  let emb : ↥H.intervals ↪ ℝ × ℝ := ⟨p, by
    intro i j he
    by_contra hne
    rcases hs hne with h|h
    · rw [← he] at h
      exact (ht i).not_ge h
    · rw [he] at h
      exact (ht j).not_ge h⟩
  let G : Band := {
    intervals := Finset.univ.map emb
    pos := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
      exact (H.pos _ i.property).trans_le (hl i)
    lt := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
      exact ht i
    separated := by
      intro z hz w hw hne
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hw
      exact hs (ne_of_apply_ne _ hne) }
  have hcard : G.card = H.card := by simp [Band.card, G]
  have hsub : G.carrier ⊆ H.carrier := by
    intro x hx
    obtain ⟨z,hz,ha,hb'⟩ := G.mem_carrier.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact H.interval_subset i.property ⟨(hl i).trans ha,hb'.trans (hu i)⟩
  have hlog := log_nonneg (by exact_mod_cast (show 1 ≤ m by omega) : (1:ℝ) ≤ m)
  obtain ⟨h₁,h₂⟩ := log_bounds hm
  refine ⟨G, ⟨hsub.trans hH.subset, ?_, ?_, ?_⟩, hsub, hcard⟩
  · rw [hcard]
    have h' := (mul_le_mul_of_nonneg_right hc hlog).trans hH.le_card
    have h'' : 4 * log m ≤ (H.card:ℝ)*L := by
      rw [div_mul_eq_mul_div] at h'
      exact (div_le_iff₀ hp).mp h'
    have h : (Nat.log 2 m : ℝ) ≤ (L:ℝ) * H.card := by linarith
    exact_mod_cast h
  · rw [hcard]
    have h' := hH.card_le.trans (mul_le_mul_of_nonneg_right ((inv_le_inv₀ cp (by positivity)).mpr hc) hlog)
    rw [inv_div] at h'
    have h : (H.card:ℝ) ≤ (L:ℝ) * (Nat.log 2 m : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h₂ hp.le]
    exact_mod_cast h
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact (hk i).1

private lemma good_ray (hb : 0 < b) (hL : 0 < L) {z : ℝ × ℝ} (hz : z ∈ ladder b L) :
    1/(b:ℝ) ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b := by
  obtain ⟨n,_,hi,rfl⟩ := mem_ladder.mp hz
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  have lo : 1/(b:ℝ) ≤ (marks L n:ℝ)/((b:ℝ)*L) := by
    field_simp
    exact_mod_cast mark_le L n
  exact ⟨lo,lt_mul_of_one_lt_left (lt_of_lt_of_le (by positivity) lo) (by simp [lp]),hi⟩

private lemma separated_ray (hb : 0 < b) (hL : 0 < L) {z w : ℝ × ℝ}
    (hz : z ∈ ladder b L) (hw : w ∈ ladder b L) (hne : z ≠ w) :
    z.2 < w.1 ∨ w.2 < z.1 := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  have sep {n j : ℕ} (h : n < j) :
      (ray b L (marks L n)).2 < (ray b L (marks L j)).1 := by
    dsimp only [ray]
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right ((spacing hL n).1.trans_le
      (by exact_mod_cast (strictMarks L).monotone (show n+1 ≤ j from h))) (by positivity)
  obtain ⟨i,_,_,rfl⟩ := mem_ladder.mp hz
  obtain ⟨j,_,_,rfl⟩ := mem_ladder.mp hw
  rcases lt_trichotomy i j with h|rfl|h
  · exact Or.inl (sep h)
  · exact (hne rfl).elim
  · exact Or.inr (sep h)

theorem small_pos (hL : 0 < L) : 0 < small L := by
  unfold small
  positivity

end
end DilationGrid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
