import RH.Bounds.PrimePowers.Readout.RowBlocks

noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open RampBand
open scoped Classical
namespace UniformDigits.BinomialRead
namespace Rows
variable {ι L : Type} [Fintype ι] (A : ι → Intervals) (n w H : ℕ)
variable {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod 2)) [Finite L]
    (V : View Plane L) (z : Bit A n w → L → ZMod 2)
    (s : Finset (Bit A n w)) {t : ℝ}

def state := Columns.table V (row A n w H) (dest A n w H) (priceAt A n w H s) (bitAt A n w z s)

set_option maxHeartbeats 480000 in
private theorem input_step (ht : 0 < t) (i : ι) (j : Fin (A i).e)
    (hi : (Sum.inl ⟨i,j⟩ : Bit A n w) ∉ s) :
    let b : Bit A n w := .inl ⟨i,j⟩
    J.toFamily.graded ((state A n w H (V ⊔ View.copy (site A n w b) (z b)) z (insert b s)).graded t) ≤
      J.toFamily.graded ((state A n w H V z s).graded t) + value G (expense A n w b/t) := by
  intro b
  let S (d : Index A n w) := d.1 = b
  let u (d : Index A n w) := if S d then (row A n w H d).b else 0
  have init (k : (A i).Key) :
      priceAt A n w H s ⟨b,k⟩ = (A i).power j k := by
    rw [priceAt,ite_eq_right hi];rfl
  have after (k : (A i).Key) :
      priceAt A n w H (insert b s) ⟨b,k⟩ = (A i).retained j k := by
    rw [priceAt,ite_eq_left (Finset.mem_insert_self ..)];rfl
  have uh (k : (A i).Key) : u ⟨b,k⟩ = (A i).backCost k := by
    rw [show u ⟨b,k⟩ = (row A n w H ⟨b,k⟩).b from ite_eq_left rfl];rfl
  have hp : Columns.Compatible S (priceAt A n w H s) u (priceAt A n w H (insert b s))
      (A i).upper := by
    constructor
    · obtain ⟨k⟩ := (A i).key_ne
      exact ⟨⟨b,k⟩,rfl⟩
    · rintro ⟨d,k⟩ hd
      change d = b at hd
      subst d
      erw [init,uh]
      exact ⟨mul_pos (A i).hpos ((A i).digit _ _),mul_pos (A i).hpos ((A i).right _)⟩
    · rintro ⟨d,k⟩ hd
      change d = b at hd
      subst d
      erw [init,after]
      exact (A i).retain_le j k
    rintro ⟨d,k⟩ hd
    change d = b at hd
    subst d
    obtain ⟨l,r,f,hs⟩ := (A i).neighbor j k (A i).cap
    refine ⟨⟨b,l⟩,rfl,r,f,?_⟩
    erw [init,init,after,uh,uh]
    exact hs
  rw [← bill_eq A n w i j]
  refine Columns.compare V (row A n w H) (dest A n w H) (priceAt A n w H s) (bitAt A n w z s)
    S J ht (site A n w b) (z b) _ u _ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · rintro ⟨d,k⟩ hd
    change d = b at hd
    subst d; rfl
  · intro d hd
    change d.1 = b at hd
    simp [bitAt,hd,show b ∉ s from hi]
  · intro d hd
    change d.1 = b at hd
    simp [bitAt,hd,b]
  · intro d hd
    change d.1 ≠ b at hd
    simp [bitAt,hd]
  · intro d hd
    change d.1 ≠ b at hd
    simp [priceAt,hd]
  exact fun d hd => ite_eq_right hd

variable [Nonempty L]

set_option maxHeartbeats 700000 in
private theorem output_step (ht : 0 < t) (r : Fin n × Fin w) :
    let b : Bit A n w := .inr r
    J.toFamily.graded ((state A n w H (V ⊔ View.copy (site A n w b) (z b)) z (insert b s)).graded t) ≤
      J.toFamily.graded ((state A n w H V z s).graded t) + value G (expense A n w b/t) := by
  intro b
  let x : Index A n w := ⟨b,()⟩
  let T := state A n w H V z s
  have same : priceAt A n w H (insert b s) = priceAt A n w H s := by
    funext d
    by_cases h : d.1 = b
    · obtain ⟨d,k⟩ := d
      change d=b at h
      subst d
      unfold priceAt
      split <;> split <;> rfl
    simp [priceAt,h]
  have hz : bitAt A n w z (insert b s) = bitAt A n w z s := by
    funext d
    by_cases h : d.1 = b
    · simp [bitAt,h,b]
    simp [bitAt,h]
  have xx : T.Taps (Signal.C (z b) + Signal.var x) ⟨(1/4:ℝ) • axis,-(seed H/64)⟩ := by
    have h : T.tap x = Signal.C (z b) + Signal.var x := by
      change Signal.C (bitAt A n w z s x) + _ = _
      simp [bitAt,x,b]
    have e : T.loc x = ⟨(1/4:ℝ) • axis,-(seed H/64)⟩ := by
      change (⟨dest A n w H x,-priceAt A n w H s x⟩:Pair) = _
      unfold priceAt
      split <;> rfl
    rw [←h,←e]
    exact Taps.tap (T:=T) x
  have hq := Columns.output_copy J H ht (T:=T) (x:=x) rfl xx
  unfold state
  rw [same,hz]
  exact hq

/-- At every step a disjoint block of columns is changed. The output
step keeps the old columns. Neither step changes an earlier label. -/
theorem sweep (ht : 0 < t) :
    let labels (b : Bit A n w) := View.copy (site A n w b) (z b)
    J.toFamily.graded ((state A n w H (V ⊔ s.sup labels) z s).graded t) ≤
      J.toFamily.graded ((state A n w H V z ∅).graded t) +
        value G ((∑ b ∈ s, expense A n w b)/t) := by
  intro labels
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,sup_bot_eq,Finset.sum_empty,zero_div,value_zero,add_zero]
  | @insert b s hb ih =>
    let W := V ⊔ s.sup labels
    have step : J.toFamily.graded ((state A n w H (W ⊔ labels b) z (insert b s)).graded t) ≤
        J.toFamily.graded ((state A n w H W z s).graded t) + value G (expense A n w b/t) := by
      rcases b with ⟨i,j⟩|r
      · exact input_step A n w H J W z s ht i j hb
      exact output_step A n w H J W z s ht r
    rw [Finset.sup_insert,sup_comm (labels b),← sup_assoc,Finset.sum_insert hb,
      add_comm (expense A n w b),add_div,value_add,← add_assoc]
    exact step.trans (add_le_add_left ih _)

theorem reserve_le (ht : 0 < t) :
    showRows G (fun (_ : Unit) => J.center (V ⊔ View.join (fun b => View.copy (site A n w b) (z b)))) +
       value G (∑ i, (reserve A n w H i).dummy t) ≤
      J.toFamily.bose (RingHom.id (ZMod 2)) t (V.maskBose (mask A n w H) (z ∘ Sigma.fst)) +
        value G (((∑ i, (A i).e * (A i).limit) + n*w)/t) := by
  have he : ∑ b, expense A n w b = (∑ i, (A i).e * (A i).limit) + n*w := by
    simp [expense,Fintype.sum_sum_type,Fintype.sum_sigma]
  have sw := sweep A n w H J V z Finset.univ ht
  dsimp only [state] at sw
  have u : priceAt A n w H Finset.univ = nextCost A n w H := by funext i; simp [priceAt]
  have e : priceAt A n w H ∅ = cost A n w H := by funext i; simp [priceAt]
  have y : bitAt A n w z ∅ = z ∘ Sigma.fst := by funext i; simp [bitAt]
  rw [he,u,e,y] at sw
  rw [View.join_eq_sup,old_eq,←Columns.price_eq]
  exact (Columns.retained_cost (row A n w H) (dest A n w H) (nextCost A n w H)
    (separated' A n w H) J _ _ ht).trans sw

end Rows
end UniformDigits.BinomialRead
end
