module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Weights.FireStatic
public import RH.Geometry.Approximation.Offers
public import RH.Coefficients.Masks.ProofScalar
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
variable (S : Cook R K G v₀) (hcal : S.P.Calibrated)

variable [Finite I] [Nonempty I] [Finite J] [Nonempty J]

section
variable [Fintype Y] {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    {b : J → Pair} {B : J → Y → R}

include hcal in
omit [Nonempty I] [Nonempty J] in
/-- A common upper bound f on all placement differences costs at most
the number of independent coordinates times the quote of f. -/
lemma cost_quoted (ha : Regular r a A) (fa : Full r a A)
    (hb : Regular r b B) (fb : Full r b B)
    {f : PL} (hf : Flat f) (cover : ∀ i p, ∃ j, B j = A i ∧ a i p ≤ b j p + f p) :
    S.cost r a A ≤ S.cost r b B + value G (Fintype.card Y * quote S.t f) := by
  let n : ℝ := Fintype.card Y
  refine le_eps fun ε he => ?_
  have hz : 0 < n+1 := by unfold n; positivity
  obtain ⟨u,hu,h'⟩ := exists_lt_of_csInf_lt (hf.upper S.ht)
    (lt_add_of_pos_right (quote S.t f) (div_pos he hz))
  rw [add_assoc,← value_add]
  have p := (lt_div_iff₀ hz).mp (sub_lt_iff_lt_add'.mpr h')
  have e : n*u ≤ n*quote S.t f + ε := by linarith only [p,hf.le_offer S.ht hu]
  refine le_trans ?_ (add_le_add_right (value_le e) _)
  obtain ⟨l,m,hl,hm,g,rfl⟩ := hu
  rw [←(value_cancellable G (n * quoteList S.t l)).add_le_add_iff_right,
     add_assoc,←value_add,mul_sub,sub_add_cancel]
  refine S.compare_hinges hcal ha fa hb fb hl hm fun i p => ?_
  obtain ⟨j,u,h⟩ := cover i p
  refine ⟨j,u,(add_le_add_left h _).trans ?_⟩
  rw [add_assoc]
  exact add_le_add_right (g p) _
end

lemma attained (a : I → Pair) (p : Plane) : ∃ i, a i p = env a p := by
  simpa [env, PL.finSup_apply] using exists_eq_finSup fun i => a i p

include hcal in
lemma scalar_compare {a : I → Pair} {b : J → Pair} {c : Pair}
    (ha : TopTap a c) (hb : TopTap b c) {f : PL} (hf : Flat f)
    (h : env a - env b ≤ f) :
    S.scalar c a ≤ S.scalar c b + value G (quote S.t f) := by
  have full {D : Type} {x : D → Pair} (t : TopTap x c) :
      Full (fun _ : Unit => c) x (fun _ _ => (1:R)) :=
    fun _ => let ⟨i,e⟩ := t.mem; ⟨i,e,coord_unit.symm⟩
  have e := S.cost_quoted hcal (fun i _ _ => ha.below i) (full ha)
    (fun j _ _ => hb.below j) (full hb) hf (fun i p => by
      obtain ⟨j,hj⟩ := attained b p
      exact ⟨j,rfl,hj.symm ▸ (le_env a i p).trans (sub_le_iff_le_add'.mp (h p))⟩)
  simpa [scalar] using e

include hcal in
/-- All maximal taps have the designated placement. -/
lemma scalar_eq {a : I → Pair} {c : Pair} (ha : TopTap a c) :
    S.scalar c a = value G (quote S.t (env a - c.pl)) := by
  let b := fun _ : Unit => c
  have hb : TopTap b c := ⟨⟨(), rfl⟩, fun _ => .refl _⟩
  have up := S.scalar_compare hcal ha hb ha.flat (by simp [b,env_const])
  have lo := S.scalar_compare hcal hb ha ha.flat.neg (by simp [b,env_const])
  rw [S.scalar_base c b (fun _ => rfl),zero_add] at up
  rw [S.scalar_base c b (fun _ => rfl),ha.flat.quote_neg S.ht] at lo
  exact le_antisymm up (by simpa only [add_assoc,←value_add,neg_add_cancel,value_zero,add_zero,
    zero_add] using add_le_add_left lo (value G (quote S.t (env a - c.pl))))

section
variable [Fintype Y]
 {r : Y → Pair} {a : I → Pair} {A : I → Y → R}

def spread (a : I → Pair) (d : J → Pair) : I × J → Pair :=
  fun x => a x.1 + d x.2

lemma env_spread (a : I → Pair) (d : J → Pair) :
    env (spread a d) = env a + env d := by
  ext p
  rw [PL.add_apply]
  apply le_antisymm
  · apply env_le
    rintro ⟨i,j⟩
    simpa only [spread,Pair.add_apply,Pair.pl_apply] using add_le_add (le_env a i p) (le_env d j p)
  obtain ⟨i,hi⟩ := attained a p
  obtain ⟨j,hj⟩ := attained d p
  rw [←hi,←hj]
  simpa only [spread,Pair.add_apply,Pair.pl_apply] using le_env (spread a d) (i,j) p

include hcal in
omit [Nonempty I] in
lemma spread_cost (ha : Regular r a A) (fa : Full r a A)
    {d : J → Pair} (hd : TopTap d 0) :
    S.cost r (spread a d) (fun ix => A ix.1) =
      S.cost r a A + value G (Fintype.card Y * quote S.t (env d)) := by
  obtain ⟨i,hi⟩ := hd.mem
  have hr : Regular r (spread a d) (fun ix => A ix.1) := by
    rintro ⟨i,j⟩ y h
    rcases hd.below j with e|e
    · simpa [spread,e] using ha i y h
    · exact .inr ((add_lt_of_neg_right (a i).b e).trans_le (ha i y h).le)
  have full : Full r (spread a d) (fun ix => A ix.1) := by
    intro y
    obtain ⟨k,e,f⟩ := fa y
    exact ⟨(k,i),by simp [spread,hi,e],f⟩
  apply le_antisymm
  · refine S.cost_quoted hcal hr full ha fa hd.flat_zero ?_
    exact fun k p => ⟨k.1,rfl,by
      simpa only [spread,Pair.add_apply,Pair.pl_apply] using add_le_add_right (le_env d k.2 p) (a k.1 p)⟩
  have bound := S.cost_quoted hcal ha fa hr full hd.flat_zero.neg (fun k p => by
      obtain ⟨j,hj⟩ := attained d p
      exact ⟨(k,j),rfl,by simp [spread,Pair.add_apply,hj]⟩)
  rw [hd.flat_zero.quote_neg S.ht,mul_neg] at bound
  simpa only [add_assoc,←value_add,neg_add_cancel,value_zero,add_zero] using
    add_le_add_left bound (value G (Fintype.card Y * quote S.t (env d)))
end

end Cook
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
