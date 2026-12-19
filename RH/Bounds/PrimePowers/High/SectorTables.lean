module
public import RH.Bounds.PrimePowers.Schedule.SectorRun
public import RH.Prices.Places.Slopes.OffsetPool
public import RH.Prices.Places.Sensors.SectorThermal
public import RH.Bounds.PrimePowers.High.Bridge
public import RH.Bounds.PrimePowers.High.Once
import all RH.Bounds.PrimePowers.High.Bridge
import RH.Geometry.Approximation.FinSup
import RH.Bounds.PrimePowers.High.Propagate
import RH.Bounds.PrimePowers.High.Install
import RH.Bounds.PrimePowers.Low.Frob
import RH.Coefficients.Phase.Basic

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Filter NumberField Primes OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
  {s : Scale q P}
  {V : View Plane L} {n : ℕ} {S : Sensors (𝓞 K) L} {z : Fin n → L → 𝓞 K}

/-- One finite table for the batch, valid at every output. -/
public lemma integral_tags {h : ℝ} {hist : Hist} {block : Block}
    {boost : Band} {gain lo hi : ℝ}
    (sur : Surplus s h hist block boost gain lo hi)
    {low high : ℚ} (ht : (high:ℝ) = (radius P).inner/2)
    (hρ : 0 < (low:ℝ)) {b : Batch} (hb : b ∈ block)
    {book : History.Book} (good : book.good) (used : b ∈ book.hist.flatten)
    (old : hist.flatten ⊆ book.hist.flatten) :
    ∃ A : Gain.Table (b.left (radius P)) (b.right (radius P)),
      ((∀ p, A.order p ≤ s.m) ∧ A.N = rowCount low high ∧ A.δ = ExactPrice.Offset.SlopeStep.margin book (b.right (radius P))) ∧
      Gain.Certified (fun p => p ∈ ExactPrice.Offset.SlopeStep.pool book s.b) (h + gain) A ∧
      ∀ v : FinPlace K, ∀ {Y : Type} {U : Bose v.whole L Y} {e},
        (((install (shape (radius P)) z S hist).map v.toWhole).bose V).Embeds U e →
        (s.m < v.resPrime.val → CoreTags s v z low U) →
        ∀ j, A.order v.resPrime ≤ v.resPrime.val ∧
          ∃ l, U.Tag v.resPrime.val (A.order v.resPrime) (Signal.C (v.toWhole ∘ z j)) l ∧
            A.request (shape (radius P) b) v.resPrime l := by
  let r := radius P
  let T := install (shape r) z S hist
  let ρ := (low:ℝ)
  let w := min ρ (r.inner / 2) / 2
  have hw : 0 < w := half_pos (lt_min hρ (half_pos r.inner_pos))
  have hu := (b.left_lt_scale r).trans (b.scale_lt_right r)
  let N := rowCount low high
  have fine : (b.right r-b.left r)/(N+1:ℝ) < b.left r*w/2 := row_fine b r hρ ht
  let c := Gain.Bend.node (b.left r) (b.right r) N
  obtain ⟨x,selected⟩ := Gain.collect_tables fun i : Fin (N+2) =>
    split_primes s.core boost s.m (b.left_pos r) hu
      (Gain.Bend.node_mem hu N i) hw (fun y hy => sur.disjoint b hb y hy y hy)
  have hx i := (selected i).1
  have close i := (selected i).2.1
  let main i := s.core.primes (x i)
  let aux i := boost.primes (x i)
  let D i := main i ∪ aux i
  let primary := Gain.primeKeys main
  let all := Gain.primeKeys D
  have fixed {i p} (hi : p ∈ D i) : p ∈ primary ↔ p ∈ main i := by
    refine ⟨fun h => ?_,fun h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩⟩
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_union.mp hi).resolve_right fun ha =>
      Finset.disjoint_left.mp (sur.disjoint b hb (x k) (hx k) (x i) (hx i))
        hk ha
  let ε := ExactPrice.Offset.SlopeStep.margin book (b.right r)
  have ep : 0 < ε := ExactPrice.Offset.SlopeStep.margin_pos _ _ (b.scale_pos.trans (b.scale_lt_right r))
  have cheap : ε ≤ b.left r / 100 := ExactPrice.Offset.SlopeStep.margin_le r good used
  let A : Gain.Table (b.left r) (b.right r) :=
    ⟨w,ε,N,hw,ep,fine,D,
      windowOrder s.m primary all⟩
  have level (p) : A.order p ≤ s.m := by
    dsimp only [A,windowOrder]
    split
    · exact le_rfl
    · split
      · exact (show 1 ≤ s.m from le_trans (by decide) s.m_ge)
      · exact Nat.zero_le _
  refine ⟨A,⟨level,rfl,rfl⟩,⟨?_,?_⟩,?_⟩
  · intro i
    apply (sur.enough b hb (x i) (hx i)).trans
    have weight : (∑ p ∈ D i, ((if p ∈ main i then s.m else 1 : ℕ):ℝ) * dLog p) =
        s.m * s.core.weight (x i) dLog +
        boost.weight (x i) dLog := (selected i).2.2.2
    rw [← weight]
    apply le_of_eq
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpa : p ∈ all := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
    simp [A,windowOrder,fixed hp,hpa]
  · intro p i h
    exact ExactPrice.Offset.SlopeStep.member good used old hb sur (hx i) (Finset.mem_union.mp h)
  intro v Y U e emb core j
  have hx₀ i := (b.left_pos r).trans_le (hx i).1
  have move (i) {t : ℝ} (ht : |Real.log t - Real.log (c i)| ≤ w) :
      |Real.log t - Real.log (x i)| ≤ min ρ (r.inner / 2) :=
    (abs_sub_le _ (Real.log (c i)) _).trans
      ((add_le_add ht (close i).le).trans (by unfold w; linarith))
  have hp₀ : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
  by_cases active : v.resPrime ∈ all
  · obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp active
    by_cases hm : v.resPrime ∈ primary
    · rw [show A.order v.resPrime = s.m from ite_eq_left hm]
      have hp := (fixed hk).mp hm
      have cut := sur.cutoff b hb (x k) (hx k) v.resPrime hp
      obtain ⟨f,htag,hcert⟩ := core cut j
      refine ⟨cut.le,f,htag,?_⟩
      intro i hi y hy hnear
      have hxC := s.core.mem_primes.mp ((fixed hi).mp hm)
      refine (add_le_add le_rfl cheap).trans ?_
      exact (shape_low_core hy).trans
        (hcert _ (hx₀ i) hxC y ((b.left_pos r).trans_le hy.1) (le_min_iff.mp (move i hnear)).1)
    rw [show A.order v.resPrime = 1 by simp [A,windowOrder,hm,active]]
    refine ⟨v.resPrime.property.one_lt.le,?_⟩
    have useBoost (i) (hi : v.resPrime ∈ D i) :
        v.resPrime ∈ boost.primes (x i) :=
      (Finset.mem_union.mp hi).resolve_left (mt (fixed hi).mpr hm)
    have hp := useBoost k hk
    -- A used boost guarantees nonempty history. Read each old batch once.
    obtain ⟨b₁,hb₁,_⟩ := sur.backing b hb _ (boost.mem_primes.mp hp)
    let J := Fin hist.flatten.length
    obtain ⟨t₀,_⟩ := List.mem_iff_get.mp hb₁
    have : Nonempty J := ⟨t₀⟩
    let l (t : J) := (shape r (hist.flatten.get t)).mask.profile.rescale v.resPrime.val
    have tag1 : ((T.map v.toWhole).bose V).Tag v.resPrime.val 1
        (Signal.C (v.toWhole ∘ z j)) (finSup l) := by
      refine finSup_induction (fun _ _ => Bose.Tag.sup) ?_
      intro t
      have told : T.Has (z j) (shape r (hist.flatten.get t)) :=
        install_has _ z S j (List.get_mem _ _)
      exact told.root_at V (v:=v)
    refine ⟨finSup l,?_,?_⟩
    · simpa using emb.tag tag1
    intro i hi y hy hnear
    obtain ⟨b₀, hb₀, hstage, hxp⟩ :=
      sur.backing b hb _ (boost.mem_primes.mp (useBoost i hi))
    obtain ⟨t,ht⟩ := List.mem_iff_get.mp hb₀
    apply le_trans _ (le_finSup l t y)
    unfold l
    rw [ht,PL.rescale_apply, Tent.mask_profile]
    refine (add_le_add le_rfl cheap).trans ?_
    exact shape_low_boost hstage (hx₀ i) hp₀ hxp hy (le_min_iff.mp (move i hnear)).2
  · have hm : v.resPrime ∉ primary := by
      intro h
      obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp h
      exact active (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_union.mpr (.inl hk)⟩)
    rw [show A.order v.resPrime = 0 by simp [A,windowOrder,hm,active]]
    refine ⟨Nat.zero_le _,0,.bottom,?_⟩
    intro i hi
    exact False.elim (active (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
