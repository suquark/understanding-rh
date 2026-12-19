module
public import RH.Digits.Recovery.Depth.ResidueTilt

/-! The two terms in the residual product need different linear bounds.
Make them agree at a cut in the fan. Each bin then lies on one side or
the other. On the back half-plane the shared holding cell suffices. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Rate
open OAI.NumberTheory.Transcendence.Tensor Params
variable {q d h : ℕ} {p : Params q} {P : Plane}

def wall (W : Walls p) (i : p.Bin) (P : Plane) := (p.Kcom ⊔ W.poly i).support P

theorem escape (W : Walls p) {i : p.Bin} (e : P ∉ i.sector) :
    p.W * ‖P‖ ≤ wall W i P :=
  (W.wall i P e).trans (Cell.support_mono (show W.poly i ≤ p.Kcom ⊔ W.poly i from le_sup_right) P)

theorem unique (W : Walls p) {i : p.Bin} (hi : P ∈ i.sector)
    (j : p.Bin) (ne : j ≠ i) : p.W * ‖P‖ ≤ wall W j P :=
  escape W (fun hj => ne (Bin.eq_of_sector hj hi))

private theorem across {a b c u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (meet : u * (b-c) = v * (c-a)) (P : Plane) :
    (c * P 0 ≤ P 1 → left u b P ≤ right v a P) ∧
    (P 1 ≤ c * P 0 → right v a P ≤ left u b P) := by
  have eq := congrArg (· * P 0) meet
  constructor <;> intro e <;> refine max_le_max ?_ le_rfl <;>
    linarith only [eq,mul_le_mul_of_nonneg_left e (add_nonneg hu hv)]

private theorem dispatch {a b c : ℝ}
    (u : ℝ) (hu : 0 < u) (v : ℝ) (hv : 0 < v)
    (hu' : u = tilt p h d (b-c)) (hv' : v = tilt p h d (c-a)) :
    u * (b-c) = v * (c-a) := by
  have left : (b-c) ≠ 0 := fun e => by simp [hu',tilt,e] at hu
  have right : (c-a) ≠ 0 := fun e => by simp [hv',tilt,e] at hv
  rw [hu',hv',tilt,tilt]
  field_simp

private theorem take_left {x : p.Bin} (W : Walls p) (hx : x.reg) {b : ℝ}
    (u : ℝ) (hcost : ∀ P, left u b P ≤ p.W * ‖P‖)
    (e : ∀ a ∈ x.I, u * (b-a) ≤ top p h)
    (P : Plane) :
    left u b P ≤ max (span p 1 h P) (wall W x P) := by
  by_cases ex : P ∈ x.sector
  · obtain ⟨s,t⟩ := hx.sector ex
    have r := mul_le_mul_of_nonneg_right (e _ t) s.le
    rw [mul_assoc, sub_mul, slope,div_mul_cancel₀ _ s.ne'] at r
    refine le_max_of_le_left (max_le_max ?_ le_rfl)
    simpa only [Nat.cast_one,div_one] using r
  · exact le_max_of_le_right ((hcost P).trans (escape W ex))

private theorem take_right {y : p.Bin} (W : Walls p) (hy : y.reg) {a : ℝ}
    (v : ℝ) (hc : ∀ P, right v a P ≤ p.W * ‖P‖)
    (e : ∀ b ∈ y.I, v * (b-a) ≤ top p h / d)
    (P : Plane) : right v a P ≤ max (span p d h P) (wall W y P) := by
  by_cases ey : P ∈ y.sector
  · obtain ⟨s,t⟩ := hy.sector ey
    have r := mul_le_mul_of_nonneg_right (e _ t) s.le
    rw [mul_assoc, sub_mul, slope,div_mul_cancel₀ _ s.ne'] at r
    exact le_max_of_le_left (max_le_max r le_rfl)
  · exact le_max_of_le_right ((hc P).trans (escape W ey))

open scoped Classical in
theorem rates {x y w : p.Bin} (W : Walls p) (r : x.Retain y w (d+1))
    (hd : 0 < d) (hk : d+1 ≤ p.k) (hh : h+1 ≤ 3*p.k) :
    ∃ (f g : Plane → ℝ) (s : Finset p.Bin),
    View.Knows.OnCell f ∧ View.Knows.OnCell g ∧
    (∀ P, f P ≤ max (span p 1 h P) (wall W x P)) ∧
    (∀ P, f P ≤ wall W y P) ∧
    (∀ P, g P ≤ max (span p d h P) (wall W y P)) ∧
    (∀ P, g P ≤ wall W x P) ∧
    (∀ i P, (if i ∈ s then f else g) P ≤ wall W i P ∨
      ((if i ∈ s then f else g) P ≤ min (f P) (g P) ∧
        ∀ j, j ≠ i → (if i ∈ s then f else g) P ≤ wall W j P)) ∧
    (∀ P, span p (d+1) (h+1) P ≤ max ((if w ∈ s then f else g) P) (wall W w P)) := by
  have ha : x.hi ∈ x.I := ⟨r.regX.lo_lt_hi.le,le_rfl⟩
  have hb : y.lo ∈ y.I := ⟨le_rfl,r.regY.lo_lt_hi.le⟩
  have hc : w.lo ∈ w.I := ⟨le_rfl,r.regW.lo_lt_hi.le⟩
  let u := tilt p h d (y.lo-w.lo)
  let v := tilt p h d (w.lo-x.hi)
  obtain ⟨hu,hU,hv,hV⟩ := allowances r hd hk hh ha hb hc
  have l := left_bound hu.le hU (r.regY.abs_le hb)
  have t := right_bound hv.le hV (r.regX.abs_le ha)
  have meet := dispatch u hu v hv (b:=y.lo) (a:=x.hi) (c:=w.lo) (h:=h) (d:=d)
    (p:=p) rfl rfl
  let s := Finset.univ.filter (upper p w.lo)
  refine ⟨left u y.lo, right v x.hi, s, left_closed _ _, right_closed _ _,
    take_left W r.regX u l (fun _ h' => (control r hd hk hh h' hb hc).1), ?_,
    take_right W r.regY v t (fun _ h' => (control r hd hk hh ha h' hc).2), ?_, ?_, ?_⟩
  · intro P
    by_cases hy : P ∈ y.sector
    · obtain ⟨s,hl⟩ := r.regY.sector hy
      have hp : y.lo * P 0 ≤ P 1 := (le_div_iff₀ s).mp hl.1
      exact max_le ((mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr hp)).trans
        (Cell.support_nonneg _ P)) (Cell.support_nonneg _ P)
    · exact (l P).trans (escape W hy)
  · intro P
    by_cases hx : P ∈ x.sector
    · obtain ⟨s,hl⟩ := r.regX.sector hx
      have hp : P 1 ≤ x.hi * P 0 := (div_le_iff₀ s).mp hl.2
      exact max_le ((mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr hp)).trans
        (Cell.support_nonneg _ P)) (Cell.support_nonneg _ P)
    · exact (t P).trans (escape W hx)
  · intro i P
    have cost : (if i ∈ s then left u y.lo else right v x.hi) P ≤ p.W * ‖P‖ := by
      split <;> first | exact l P | exact t P
    by_cases hi : P ∈ i.sector
    · have law := across hu.le hv.le meet P
      rcases side r.regW i hi with ⟨e,lhs⟩ | ⟨e,rhs⟩
      · have mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
        rw [ite_eq_left mem] at cost ⊢
        rcases lhs with low | high
        · exact .inl ((left_back hu.le hU (p.g_pos.le.trans r.2.1.2) low).trans
            (Cell.support_mono le_sup_left P))
        exact .inr ⟨le_min le_rfl (law.1 high), fun j ne => cost.trans (unique W hi j ne)⟩
      · have no : i ∉ s := fun mem => e (Finset.mem_filter.mp mem).2
        rw [ite_eq_right no] at cost ⊢
        exact .inr ⟨le_min (law.2 rhs) le_rfl,fun j ne => cost.trans (unique W hi j ne)⟩
    · exact .inl (cost.trans (escape W hi))
  · intro P
    by_cases he : P ∈ w.sector
    · have mem : w ∈ s := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hw := r.regW
        clear r hc
        cases w with
        | mid => exact le_rfl
        | _ => contradiction
      rw [ite_eq_left mem]
      obtain ⟨hp,hs⟩ := r.regW.sector he
      have m := mul_le_mul_of_nonneg_right (output r hd hk hh ha hb hs hc) hp.le
      rw [mul_assoc,sub_mul,slope,div_mul_cancel₀ _ hp.ne'] at m
      exact le_max_of_le_left (max_le_max m le_rfl)
    · exact le_max_of_le_right ((span_bound hh (by omega) P).trans (escape W he))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Rate
