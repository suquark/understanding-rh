module
public import RH.Coefficients.Weights.FireScalar
public import RH.Geometry.Approximation.Offers
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
open Bose Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
  {R L X Y I J : Type} [CommRing R]

namespace Cook
variable (S : Cook R K G v₀)

lemma le_add_excess [Finite L] [Finite X] [Finite I] [Finite J] [Nonempty I] [Nonempty J]
    (T : Bose R L X) (z : Signal R L X)
    {a : I → Pair} {c : Pair} (b : J → Pair)
    (h : TopTap a c) (hb : ∀ j, (b j).b < c.b)
    (ha : ∀ i, T.Taps z (a i)) (w : BoseWeight K L X := 1) :
    (T.addTaps b (fun _ => z)).fire S.P S.j S.t w ≤ T.fire S.P S.j S.t w +
      value G (quote S.t (env b - env a)⁺) := by
  have hc : T.Taps z c := by
    obtain ⟨i, rfl⟩ := h.mem
    exact ha i
  have hi := S.scalar_increment c a b T z hc ha w
  have hf := Flat.excess (f:=env b) (g:=env a)
    (show env b 0 < env a 0 by
      rw [h.origin,env,PL.finSup_apply,finSup_lt_iff]
      simpa using hb)
  have hj := h.join (b:=b) (fun j => .inr (hb j))
  have he : (env b - env a)⁺ = env (Sum.elim a b) - env a := by
    ext p
    rw [env_join, PL.sub_apply, PL.sup_apply, ← max_sub_sub_right, sub_self, max_comm]
    rfl
  refine (S.scalar_finite c a h.below).cancel.add_le_add_iff_right.mp (hi.trans ?_)
  rw [add_assoc,add_comm (value ..)]
  exact add_le_add_right (S.scalar_compare hj h hf he.ge) _

variable {D W : Type} [Finite W] [Nonempty W]
  [Fintype Y] [Finite I] [Finite J] [Nonempty J] [Finite D] [Nonempty D]
  {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
  (hreg : Regular r a A) (hf : Full r a A)
  (B : Y → R) {b : J → Pair} (hb : Regular r b (fun _ => B))
  {g : PL} (h0 : env b 0 < g 0)
  {d : W → Pair} (hd : TopTap d 0)
  {v : D → Pair} {c : Pair} (hv : TopTap v c)
  (he : g + env d ≤ env v)
  (htap : ∀ i, (model r (spread a d) (fun ix => A ix.1)).Taps
    (Signal.lin B Signal.var) (v i))

include hreg hf hb h0 hd hv he htap

lemma spread_cost_insertion :
    S.cost r (Sum.elim a b) (Sum.elim A (fun _ => B)) ≤
      S.cost r a A + value G (quote S.t (env b - g)⁺) := by
  -- Extrude both models. Both costs go up by the same amount.
  have hf' : Full r (Sum.elim a b) (Sum.elim A (fun _ => B)) := by
    intro y
    obtain ⟨i, hi, hi'⟩ := hf y
    exact ⟨.inl i, hi, hi'⟩
  rw [← (Panel.value_cancellable G
      (Fintype.card Y * quote S.t (env d))).add_le_add_iff_right,
    add_right_comm (S.cost r a A),
    ← S.spread_cost hreg hf hd, ← S.spread_cost (hreg.join hb) hf' hd]
  -- In the extruded system apply the scalar increment bound.
  have hb' (i) : (spread b d i).b < c.b := by
    have h : env (spread b d) 0 < env v 0 := by
      rw [env_spread]
      exact (add_lt_add_left h0 (env d 0)).trans_le (he 0)
    have hi := (le_env (spread b d) i 0).trans_lt h
    exact (by simpa using hi.trans_eq hv.origin)
  have hs := S.le_add_excess _ _ (spread b d) hv hb' htap
  rw [model_addTaps _ _ _ _ (fun _ => B)] at hs
  refine le_trans ?_ (hs.trans ?_)
  · -- The family of extruded taps of the joint model
    -- is just the union after extruding separately.
    apply S.cost_mono_reindex
    rintro ⟨(i | j), x⟩
    · exact ⟨.inl (i, x), rfl, rfl⟩
    · exact ⟨.inr (j, x), rfl, rfl⟩
  · -- Compare the excesses, using domination of the
    -- would-be read (plus the shift envelope) by the tap envelope.
    refine add_le_add le_rfl (Panel.value_le ?_)
    have lt : env (spread b d) 0 < env v 0 := by
      rw [env_spread]
      exact (add_lt_add_left h0 (env d 0)).trans_le (he 0)
    refine (Flat.excess lt).quote_mono (Flat.excess h0) S.ht (fun p => ?_)
    change max (env (spread b d) p - env v p) 0 ≤ max (env b p - g p) 0
    simp only [env_spread, PL.add_apply]
    refine max_le_max ?_ le_rfl
    exact (sub_le_sub_left (he p) _).trans_eq (add_sub_add_right_eq_sub _ _ _)

/-- Transfer to actual systems: if all taps and rows of the model
are available on substitution, bound the actual increment. -/
lemma insertion [Finite L] [Finite X] (T : Bose R L X)
    (z : Y → Signal R L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) (w : BoseWeight K L X := 1) :
    (T.addTaps b (fun _ => Signal.lin B z)).fire S.P S.j S.t w ≤
      T.fire S.P S.j S.t w + value G (quote S.t (env b - g)⁺) := by
  have old := (S.cost_finite hreg).cancel
  rw [← old.add_le_add_iff_right, add_right_comm (T.fire S.P S.j S.t w), add_assoc]
  exact (S.increment r a A b (fun _ => B) T z hr ha w).trans
    (add_le_add_right (S.spread_cost_insertion hreg hf B hb h0 hd hv he htap) _)

end Cook
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
