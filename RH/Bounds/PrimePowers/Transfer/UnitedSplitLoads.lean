module
public import RH.Bounds.PrimePowers.Transfer.UnitedSplitPrice

/-! Split the target value g among the primes of each sample in
proportion to their certified gains. A zero share needs no tag. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain Primes NumberField
open scoped Classical
namespace RampGeo.Split.Plan
variable {N : ℕ} {P d u g c : ℝ} {A : Grid N d u} {t : Tent} {D : Finset Nat.Primes}
    (a : Plan t A P)

lemma uniform_exact (φ : a.Offset) (flat : ∀ k, φ.val k = c) :
    (a.atPrice φ).lower c = a.atPrice a.zero := by
  have hc : 0 ≤ c := (φ.prop a.c).1.trans_eq (flat a.c)
  unfold atPrice Tent.lower Good.tent
  congr 1
  all_goals first | (funext j; refine Line.ext rfl ?_) | refine Line.ext rfl ?_
  all_goals
    simp only [lift,Line.lower_b,max_eq_left hc]
    erw [flat,show ∀ k, a.zero.val k = 0 from fun _ => rfl]
    ring

/-- Both clauses at a sample receive the very same affine correction. -/
def probe (θ : a.Offset) (i : Index N) := (a.good θ.val θ.prop).single i

lemma probe_le (θ : a.Offset) (i : Index N) (x : ℝ) :
    (a.probe θ i).W x ≤ (a.atPrice θ).W x := by
  rw [probe,Good.single_eq,formula]
  exact add_le_add le_rfl (Bend.piece_le_value ..)

lemma probe_change (θ : a.Offset) (i : Index N) (x : ℝ) :
    (a.probe θ i).W x = (a.probe a.zero i).W x + θ.val i := by
  rw [probe,probe,Good.single_eq,Good.single_eq,Bend.piece,Bend.piece]
  simp only [zero,Pi.zero_apply,add_zero,add_assoc]

lemma maximum (θ : a.Offset) (x : ℝ) : ∃ i,
    (a.atPrice θ).W x = (a.probe θ i).W x ∧
    (x ∈ Set.Icc d u → |Real.log x - Real.log (A.mesh.node i)| ≤ A.ρ) := by
  let b := A.mesh.grid a.η
  let v (i : b.I) := θ.val i
  obtain ⟨i,hi⟩ := b.exists_active v x
  refine ⟨i,?_,fun hx => (a.good θ.val θ.prop).valid.close i hx ?_⟩
  · rw [formula,probe,Good.single_eq]
    exact congrArg (t.W x + ·) hi
  · rw [←hi]
    exact fun j => b.piece_le_value _ j _

/-- Raise just this sample by another half of the room. If the single
profile now exceeds the old read, only this sample can attain the maximum.
This argument gives a strict margin without a separation argument. -/
lemma paid (w : t.Window d u P) (θ : a.Offset) (p : Nat.Primes)
    (small : ∀ k, θ.val k ≤ a.r/2)
    (hi : ∀ k, θ.val k ≤ c * ((A.ticket t p k).order * dLog p)) :
    RampTags.Covered p c (a.atPrice θ) (a.atPrice a.zero) (A.ticket t p) := by
  refine ⟨fun k => 0 < θ.val k,a.probe θ,a.r/2,half_pos a.pos,?_,?_,?_⟩
  · intro k _ x
    rw [probe_change]
    exact add_le_add (a.probe_le a.zero k x) (hi k)
  · intro k hk f hf q
    let φ : a.Offset := ⟨fun j => if j = k then θ.val k + a.r/2 else 0,by
      intro j
      dsimp only
      split
      · exact ⟨add_nonneg hk.le (half_pos a.pos).le,by linarith only [small k]⟩
      exact ⟨le_rfl,a.pos.le⟩⟩
    rw [probe_change,add_assoc]
    have eq : φ.val k = θ.val k + a.r/2 := ite_eq_left rfl
    rw [←eq,←probe_change]
    rcases le_or_gt ((a.probe φ k).W (q 0)) (max 0 ((a.atPrice a.zero).W (q 0))) with h|h
    · exact h.trans (le_max_left ..)
    have top := a.probe_le φ k (q 0)
    have hx := a.interval φ w (((le_max_left ..).trans_lt h).trans_le top)
    obtain ⟨j,hj,close⟩ := a.maximum φ (q 0)
    have ne : j = k := by
      by_contra hn
      rw [hj,a.probe_change φ j,show φ.val j = 0 from ite_eq_right hn,add_zero] at top
      exact h.not_ge ((top.trans (a.probe_le a.zero j _)).trans (le_max_right ..))
    subst j
    have mem : p ∈ A.selected k := by
      by_contra hn
      have bound := hi k
      simp only [Grid.ticket,ite_eq_right hn,Nat.cast_zero,zero_mul,mul_zero] at bound
      exact hk.not_ge bound
    apply le_trans _ (le_max_of_le_right (hf mem q hx (close hx)))
    linarith only [top,a.small φ w hx,a.upper.1,A.margin]
  · intro x hx
    obtain ⟨k,hk,_⟩ := a.maximum θ x
    refine ⟨k,?_,hk.le⟩
    rw [hk,probe_change] at hx
    exact pos_of_lt_add_right ((a.probe_le a.zero k x).trans_lt ((le_max_right ..).trans_lt hx))

lemma choose_prices (w : t.Window d u P) (hg : 0 < g) (hc : 0 < c)
    (cert : A.Certified D g) (small : c*g ≤ a.r/2) :
    ∃ θ : D → a.Offset,
      (∀ k, ∑ p, (θ p).val k = c*g) ∧
      ∀ p, RampTags.Covered p.val c (a.atPrice (θ p)) (a.atPrice a.zero) (A.ticket t p.val) := by
  let m (k : Index N) (p : Nat.Primes) := (A.ticket t p k).order * dLog p
  let v (k : Index N) := ∑ p : D, m k p.val
  have h (k) : g ≤ v k := by
    apply (cert.1 k).trans_eq
    change _ = ∑ p ∈ D.attach, m k p.val
    rw [D.sum_attach (m k),←Finset.sum_subset (s₁ := A.selected k) (s₂ := D)]
    · exact Finset.sum_congr rfl fun p hp => by simp [m,Grid.ticket,hp]
    · exact fun p h => cert.2 p k h
    · intro p _ h
      simp [m,Grid.ticket,h]
  have hv (k) := hg.trans_le (h k)
  have nonneg (k p) : 0 ≤ m k p := mul_nonneg (Nat.cast_nonneg _) (dLog_pos _).le
  have bounds (p : D) (k : Index N) :
      c*g*m k p.val/v k ≤ a.r/2 := by
    have upper : m k p.val ≤ v k :=
      Finset.single_le_sum (f:=fun q : D => m k q.val)
        (fun _ _ => nonneg _ _) (Finset.mem_univ p)
    exact ((div_le_iff₀ (hv k)).mpr
      (mul_le_mul_of_nonneg_left upper (mul_pos hc hg).le)).trans small
  let θ (p : D) : a.Offset := ⟨fun k => c*g*m k p.val/v k,fun k => ⟨div_nonneg
    (mul_nonneg (mul_pos hc hg).le (nonneg k p.val)) (hv k).le,
    (bounds p k).trans (half_le_self a.pos.le)⟩⟩
  refine ⟨θ,fun k => ?_,fun p => a.paid w (θ p) p.val (bounds p) fun k => ?_⟩
  · change (∑ p : D, c*g*m k p.val/v k) = c*g
    rw [←Finset.sum_div,←Finset.mul_sum]
    exact mul_div_cancel_right₀ _ (hv k).ne'
  · change c*g*m k p.val/v k ≤ c*m k p.val
    rw [div_le_iff₀ (hv k),mul_right_comm]
    exact mul_le_mul_of_nonneg_left (h k) (mul_nonneg hc.le (nonneg _ _))

end RampGeo.Split.Plan
end
