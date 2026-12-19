module
public import RH.Bounds.PrimePowers.Low.Tune
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A deterministic set of rational centers inside one positive interval.
Multiplying by 1+13h²/4 advances log by at least 3h² when h ≤ 1/16.
Each arithmetic midpoint covers both endpoints within 13h²/8 in log. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Mesh
open Real Set

section
variable {F : Type} [Field F] [LinearOrder F]

def step (h : F) := 1 + 13/4*h^2

def walk (h b : F) : ℕ → F → Finset F
  | 0, a => {(a+b)/2}
  | m+1, a =>
    let c := a * step h
    if c < b then insert ((a+c)/2) (walk h b m c) else {(a+b)/2}

variable [FloorSemiring F]

def points (h a b : F) := walk h b ⌈(b/a)/(3*h^2)⌉₊ a

def centers (h : F) (D : Finset (F × F)) : Finset F :=
  D.biUnion (fun p => points h p.1 p.2)

end

private theorem ceil_cast (q : ℚ) : ⌈(q:ℝ)⌉₊ = ⌈q⌉₊ := by
  apply eq_of_forall_ge_iff
  intro n
  rw [Nat.ceil_le,Nat.ceil_le]
  exact_mod_cast Iff.rfl

private theorem walk_cast (h b : ℚ) (n : ℕ) (a : ℚ) :
    (walk h b n a).image (fun q : ℚ => (q:ℝ)) = walk (h:ℝ) b n a := by
  induction n generalizing a with
  | zero => simp [walk]
  | succ n ih =>
    have cast : (↑(a*step h) : ℝ) = (a:ℝ) * step (h:ℝ) := by
      simp [step]
    rw [walk,walk]
    simp only [← cast, Rat.cast_lt]
    split
    · rw [Finset.image_insert,ih]
      simp
    · simp

theorem centers_cast (h : ℚ) (D : Finset (ℚ × ℚ)) :
    (centers h D).image (fun q : ℚ => (q:ℝ)) =
      centers (h:ℝ) (D.image (fun p => ((p.1:ℝ),(p.2:ℝ)))) := by
  rw [centers,Finset.biUnion_image,centers,Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro p _
  rw [points,points,walk_cast,← ceil_cast]
  simp

def Fits (h a b : ℝ) (s : Finset ℝ) : Prop :=
  (s.card : ℝ) ≤ (log b-log a)/(3*h^2)+1 ∧
  (∀ q ∈ s, 0 < q ∧ log q ∈ Ioo (log a) (log b)) ∧
  ∀ x ∈ Icc (log a) (log b), ∃ q ∈ s, |x-log q| ≤ 7/4*h^2

private theorem rise {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/16) :
    3*h^2 ≤ log (step h) := by
  unfold step
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ (by positivity)]
  have tiny : h^2 ≤ 1/256 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left tiny (sq_nonneg h),sq_nonneg h]

private theorem half {x y h : ℝ} (hx : 0 < x) (hy : x < y)
    (hw : y ≤ x*(1+13/4*h^2)) :
    log y - log ((x+y)/2) ≤ 7/4*h^2 ∧
    log ((x+y)/2) - log x ≤ 7/4*h^2 := by
  have m : 0 < (x+y)/2 := by linarith
  have k : (x+y)/2 ≤ x*(1+7/4*h^2) := by
    nlinarith only [hw,mul_nonneg hx.le (sq_nonneg h)]
  have j : y ≤ (x+y)/2*(1+7/4*h^2) := by
    nlinarith only [hw,mul_nonneg hx.le (sq_nonneg h),
      mul_le_mul_of_nonneg_right hy.le (sq_nonneg h)]
  have py := hx.trans hy
  rw [← log_div py.ne' m.ne',← log_div m.ne' hx.ne']
  exact ⟨(log_le_sub_one_of_pos (div_pos py m)).trans
      (by linarith only [(div_le_iff₀ m).mpr (j.trans_eq (mul_comm ..))]),
    (log_le_sub_one_of_pos (div_pos m hx)).trans
      (by linarith only [(div_le_iff₀ hx).mpr (k.trans_eq (mul_comm ..))])⟩

private theorem piece {a b h : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ a*step h) :
    0 < (a+b)/2 ∧ log ((a+b)/2) ∈ Ioo (log a) (log b) ∧
      ∀ x ∈ Icc (log a) (log b), |x-log ((a+b)/2)| ≤ 7/4*h^2 := by
  have ⟨u,v⟩ := half ha hab hb
  refine ⟨by linarith,⟨log_lt_log ha (by linarith),log_lt_log (by linarith) (by linarith)⟩,
    fun x hx => abs_le.mpr ?_⟩
  exact ⟨by linarith only [v,hx.1], by linarith only [u,hx.2]⟩

private theorem complete {h b : ℝ} (hp : 0 < h) (hs : h ≤ 1/16)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (hab : a < b)
    (bound : log b - log a ≤ (n:ℝ)*(3*h^2)) :
    Fits h a b (walk h b n a) := by
  have ab := log_lt_log ha hab
  have d : 0 < 3*h^2 := by positivity
  induction n generalizing a with
  | zero => simp at bound; linarith
  | succ n ih =>
    rw [walk]
    let c := a*step h
    have ac : a < c := lt_mul_of_one_lt_right ha
      (by unfold step; exact lt_add_of_pos_right _ (by positivity))
    have pos := ha.trans ac
    have mid := piece ha ac (h:=h) le_rfl
    split
    next lt =>
      have ac' := log_lt_log ha ac
      have cb' := log_lt_log pos lt
      have rise' : 3*h^2 ≤ log c-log a := by
        have hs' : 0 < step h := by unfold step; positivity
        rw [show c = a*step h from rfl,log_mul ha.ne' hs'.ne',add_sub_cancel_left]
        exact rise hp hs
      push_cast at bound
      obtain ⟨size,mem,cov⟩ := ih pos lt (by linarith only [rise',bound]) cb'
      refine ⟨?_,?_,?_⟩
      · have extra : ((insert ((a+c)/2) (walk h b n c)).card:ℝ) ≤
            (walk h b n c).card + (1:ℝ) := by exact_mod_cast Finset.card_insert_le _ _
        have use : (log (b:ℝ)-log c)/(3*(h:ℝ)^2)+1 ≤ (log (b:ℝ)-log a)/(3*(h:ℝ)^2) := by
          rw [← le_sub_iff_add_le',← sub_div,le_div_iff₀ d]
          linarith only [rise']
        exact extra.trans (add_le_add_left (size.trans use) 1)
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact ⟨mid.1,mid.2.1.1,mid.2.1.2.trans cb'⟩
        obtain ⟨pq,lo,hi⟩ := mem _ hq
        exact ⟨pq,ac'.trans lo,hi⟩
      · intro x hx
        rcases le_total x (log (c:ℝ)) with hc|hc
        · exact ⟨_, Finset.mem_insert_self .., mid.2.2 x ⟨hx.1,hc⟩⟩
        obtain ⟨q,hq,e⟩ := cov x ⟨hc,hx.2⟩
        exact ⟨q,Finset.mem_insert_of_mem hq,e⟩
    next ge =>
      have u := piece ha hab (le_of_not_gt ge)
      refine ⟨?_,by intro q hq; rw [Finset.mem_singleton.mp hq]; exact ⟨u.1,u.2.1⟩, fun x hx => ⟨_,by simp,u.2.2 x hx⟩⟩
      simpa using div_nonneg (sub_nonneg.mpr ab.le) d.le

theorem points_spec {h a b : ℝ} (hp : 0 < h) (hs : h ≤ 1/16)
    (ha : 0 < a) (hab : a < b) : Fits h a b (points h a b) := by
  apply complete hp hs _ ha hab
  rw [← log_div (ha.trans hab).ne' ha.ne']
  exact (log_le_self (div_nonneg (ha.trans hab).le ha.le)).trans
    ((div_le_iff₀ (by positivity : 0 < 3*h^2)).mp (Nat.le_ceil _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Mesh
