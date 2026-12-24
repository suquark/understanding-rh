module
public import RH.Tensor.Grammar.GrammarStep
import all RH.Tensor.Grammar.GrammarExpand

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step
open CutDeck
open scoped Classical

variable {D I : Type} [Fintype I] {b : I → ℕ}
    {x : ∀ i, Fin (b i) → Bool} {j : ℤ} {G : CostGate D}

def selected (L : ∀ i, Kit (b i) D) (G : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) (keep : (∀ i, (L i).Cfg (x i)) → Prop) :=
  ∑ u : ∀ i, (L i).Cfg (x i), if keep u then
    G.coeff j (bill u) * (↑(∏ i, (L i).weight (u i).rows) : ℝ) else 0

theorem selected_eq (L : ∀ i, Deck (b i) D) (P : (∀ i, (L i).Cfg (x i)) → Prop) :
    selected (fun i => (L i).full) G x j (fun u => P (fun i => (L i).proj.cfg (u i))) =
      ∑ c : ∀ i, (L i).Cfg (x i), if P c then
        G.coeff j (bill c) * (↑(∏ i, (L i).weight (c i)) : ℝ) else 0 := by
  unfold selected
  rw [sum_pi_fiber (π := fun i => (L i).proj.cfg)]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [Deck.weight, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  by_cases hp : P c
  · rw [ite_eq_left hp]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : (fun i => (L i).proj.cfg (u i).1) = c := funext fun i => (u i).2
    have h : bill (fun i => (u i).1) = bill c := by
      rw [← bill_proj (fun i => (L i).proj) (fun i => (u i).1), e]
    rw [e,ite_eq_left hp,h]
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [show (fun i => (L i).proj.cfg (u i).1) = c from funext fun i => (u i).2,ite_eq_right hp]

variable {p : Params} {w Z n N : ℕ} {L : ∀ i, CutDeck (b i) D p.rate p.K}
    {A : ∀ i, (L i).Catalog (Extended D)}

/-- A structural check can compare any number of groups at once. It is pulled
back through the entire fibre, including when the old numerical sum vanishes. -/
theorem filtered_near
    (h : ∀ i, p.Correct w Z n G (A i)) (hw : 0 < w)
    (P : (∀ i, (L i).Cfg (x i)) → Prop)
    (hb : ∀ u : ∀ i, (L i).full.Cfg (x i),
      P (fun i => (L i).proj.cfg (u i)) → G.Accept j (bill u) → volume p.q u ≤ N) :
    Near (err (2*N))
      (selected (fun i => (L i).full) G x j
        (fun u => P (fun i => (L i).proj.cfg (u i))))
      (selected (fun i => (A i).output.full) (p.gate w N G) x j
        (fun u => P (fun i => (A i).back ((A i).output.proj.cfg (u i))))) := by
  rw [selected_eq (fun i => (L i).toDeck) P,
    selected_eq (fun i => (A i).output) (fun c => P (fun i => (A i).back (c i))),
    sum_pi_fiber (fun i => (A i).back)]
  let B := Finset.univ.filter (fun c : ∀ i, (L i).Cfg (x i) =>
    P c ∧ G.Accept j (bill c) ∧ volume p.q c ≤ N)
  have hB (c) : c ∈ B ↔ P c ∧ G.Accept j (bill c) ∧ volume p.q c ≤ N := by simp [B]
  have pull (c : ∀ i, (L i).Cfg (x i)) (u : Fiber A c) :
      (fun i => (A i).back (u i).1) = c := funext fun i => (u i).2
  rw [← Finset.sum_subset (B.subset_univ),← Finset.sum_subset (B.subset_univ)]
  · refine Near.sum_budget (k := 2*w*N) (n := 4*patchBits w*N) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hP,ha,hv⟩ := (hB c).mp hc
      simp only [pull c,ite_eq_left hP]
      exact fiber (fun i => Classical.choice (exhibit (c i))) h hw ha hv
    · exact Ready.count (fun i => (h i).ready) p.qpos p.kpos hw B
        (fun c hc => ((hB c).mp hc).2.2)
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by unfold patchBits; omega)
  · intro c _ hc
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [pull c u]
    split
    · rename_i hp
      unfold CostGate.coeff
      split
      · rename_i ha
        exact False.elim (hc ((hB c).mpr ⟨hp,descend h u ha⟩))
      · rw [zero_mul]
    · rfl
  · intro c _ hc
    split
    · rename_i hp
      unfold CostGate.coeff
      split
      · rename_i ha
        have hz : ∏ i, (L i).weight (c i) = 0 := by
          by_contra hz
          have hall := Finset.prod_ne_zero_iff.mp hz
          choose u hu using fun i => (L i).lift_weight (hall i (Finset.mem_univ _))
          have he : (fun i => (L i).proj.cfg (u i)) = c := funext hu
          refine hc ((hB c).mpr ⟨hp,ha,?_⟩)
          rw [← he, volume_proj]
          exact hb u (he.symm ▸ hp) (by rw [← bill_proj (fun i => (L i).proj),he];exact ha)
        rw [hz,Int.cast_zero,mul_zero]
      · rw [zero_mul]
    · rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step
end
end

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params
open scoped Classical
open CutDeck
variable {D Y : Type} {p : Params} {b w Z n : ℕ}
    {U : CutDeck b D p.rate p.K}

/-- The usual catalogue can preserve a single displayed object per marked
vertex. Its alternative on a warm piece is literally the same window. -/
private theorem retained (h : Ready U w Z n) (patch : p.CanPatch w)
    (f : U.R → Multiset Y) (cold : ∀ r, U.heat r = 0 → f r = 0)
    (small : ∀ r, (f r).card ≤ 1) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d) (g : ∀ i, (a i).W.V → Multiset Y),
      c ≤ 2^(2 * patchBits w) ∧ (∀ i, p.AltBounds w (a i)) ∧
      (∀ y, (d.value y : ℝ) = ∑ i, (2:ℝ) ^ (a i).e * (a i).value y) ∧
      (∀ i v, (g i v).card ≤ 1) ∧
      ∀ i, (Multiset.tab id).bind (g i) = d.rows.bind f := by
  by_cases hot : ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1,fun _ => cooled p d,fun _ v => f (d.row v),
      Nat.one_le_pow _ _ (by decide),fun _ => cooled_bounds p h d (.inr hot),
      fun y => ?_,fun _ v => small _,fun i => ?_⟩
    · change _ = ∑ _i : Fin 1, (2:ℝ) ^ (0:ℤ) * d.value y
      simp
    · rw [← d.tab_row, ← show (Multiset.tab (id : d.W.V → d.W.V)).map d.row =
          Multiset.tab d.row by rw [Multiset.map_tab]; rfl, Multiset.bind_map]
      rfl
  obtain ⟨c,a,hc,ha,he⟩ := alternatives p h patch d
  refine ⟨c,a,fun _ _ => 0,hc,ha,he,by simp,fun _ => ?_⟩
  have hzero (v : d.W.V) : f (d.row v) = 0 :=
    cold _ (Nat.eq_zero_of_not_pos (fun h => hot ⟨v,h⟩))
  rw [← d.tab_row, ← show (Multiset.tab (id : d.W.V → d.W.V)).map d.row =
          Multiset.tab d.row by rw [Multiset.map_tab]; rfl, Multiset.bind_map]
  simp [hzero]

public theorem marked_catalog (h : Ready U w Z n) (patch : p.CanPatch w) (G : CostGate D)
    (f : U.R → Multiset Y) (cold : ∀ r, U.heat r = 0 → f r = 0)
    (small : ∀ r, (f r).card ≤ 1) :
    ∃ (A : U.Catalog (Extended D)) (g : A.output.R → Multiset Y),
      p.Correct w Z n G A ∧ (∀ r, (g r).card ≤ 1) ∧
      ∀ (x : Fin b → Bool) (u : A.output.Cfg x),
        u.rows.bind g = (A.back u).rows.bind f := by
  choose c a g hc ha he hsize hp using retained h patch f cold small
  let A : U.Catalog (Extended D) :=
    ⟨c,a, fun d i => tariff G d.cost (d.mass p.q) (a d i).e⟩
  let out (r : A.R) := g r.1.1 r.1.2 r.2
  refine ⟨A,out,⟨h,hc,ha,he,fun _ _ => rfl⟩,fun r => hsize _ _ _,?_⟩
  intro x u
  change u.rows.bind out = (A.before (A.pack u.rows)).bind f
  let z := A.pack u.rows
  have eq : (A.after z).bind out = (A.before z).bind f := by
    erw [Catalog.after,Multiset.bind_assoc,Catalog.before,CutDeck.flat,Multiset.bind_assoc]
    conv_rhs => rw [Multiset.bind_map]
    refine congrArg (fun t : A.Tag → Multiset Y => z.bind t) ?_
    funext t
    erw [Zipper.rows, ← show (Multiset.tab (id : (A.win t).V → (A.win t).V)).map
      (Sigma.mk t) = Multiset.tab (Sigma.mk (β := fun t => (A.win t).V) t : (A.win t).V → A.R)
        by rw [Multiset.map_tab]; rfl, Multiset.bind_map]
    exact hp t.1 t.2
  exact (congrArg (fun m => Multiset.bind m out) (A.after_pack u.valid.bal).symm).trans eq

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step
open scoped Classical
open CutDeck

variable {X I D Y : Type} {b : X → ℕ} {w Z n S : ℕ} {p : Params}
    {L : ∀ x, CutDeck (b x) D p.rate p.K}

def checked [Fintype I] (a : I → X) (U : ∀ x, Deck (b x) D)
    (f : ∀ x, (U x).R → Multiset Y) (G : CostGate D)
    (bits : ∀ i, Fin (b (a i)) → Bool) (j : ℤ)
    (P : (I → Multiset Y) → Prop) :=
  selected (fun i => (U (a i)).full) G bits j
    (fun u => P (fun i => ((U (a i)).proj.cfg (u i)).rows.bind (f (a i))))

/-- The catalogue is independent of the tuple, the external exponent, the
checks among displays and the assignment of exposed bits. -/
theorem marked_step (h : ∀ x, Ready (L x) w Z n)
    (patch : p.CanPatch w) (G : CostGate D) (hg : GateOK G S) (hw : 0 < w)
    (f : ∀ x, (L x).R → Multiset Y)
    (cold : ∀ x r, (L x).heat r = 0 → f x r = 0)
    (small : ∀ x r, (f x r).card ≤ 1) :
    ∃ (A : ∀ x, (L x).Catalog (Extended D))
      (g : ∀ x, (A x).output.R → Multiset Y),
      (∀ x, p.Correct w Z n G (A x)) ∧ (∀ x r, (g x r).card ≤ 1) ∧
      ∀ {I : Type} [Fintype I] (a : I → X)
        (bits : ∀ i, Fin (b (a i)) → Bool) (j : ℤ)
        (P : (I → Multiset Y) → Prop) (N N' : ℕ),
        (∀ u : ∀ i, (L (a i)).full.Cfg (bits i),
          P (fun i => ((L (a i)).proj.cfg (u i)).rows.bind (f (a i))) →
          G.Accept j (bill u) → volume p.q u ≤ N) →
        4*p.a*p.K * ∑ i, b (a i) ≤ N → N ≤ p.a*N' → p.depth w N ≤ S →
        Near (err (2*N)) (checked a (fun x => (L x).toDeck) f G bits j P)
          (checked a (fun x => (A x).output) g (p.gate w N G) bits j P) ∧
        Budgeted (fun i => (A (a i)).output.full) (p.gate w N G) bits j p.q N'
          (fun e => -(S:ℤ) ≤ e) := by
  choose A g good size back using fun x => Params.marked_catalog
    (h x) patch G (f x) (cold x) (small x)
  refine ⟨A,g,good,size,?_⟩
  intro I inst a bits j P N N' bound ports hf hd
  have hA := fun i => good (a i)
  refine ⟨?_,budgeted hA hg hw ports hf hd⟩
  let keep (c : ∀ i, (L (a i)).Cfg (bits i)) := P (fun i => (c i).rows.bind (f (a i)))
  have hnear := filtered_near (x := bits) hA hw keep bound
  unfold checked
  simpa only [keep, back] using hnear

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open scoped Classical
open CutDeck

variable {D : Type} {b w Z n K S : ℕ} {U : Kit b D}
def showTag (a : ℕ) : Multiset ℕ := if a=0 then 0 else {a}

theorem showTag_small (a : ℕ) : (showTag a).card ≤ 1 := by
  unfold showTag
  split <;> simp

def lift (U : Kit b D) (t : U.R → ℕ) : Kit b (Option D) where
  R := U.R
  terminal := U.terminal
  bit := U.bit
  K := U.K
  sock := U.sock
  pos := U.pos
  sound := U.sound
  charge r d := match d with
    | some i => U.charge r i
    | none => -(t r : ℤ)
  heat r := if t r = 0 then U.heat r else max 1 (U.heat r)
  wt := U.wt
  cheap := U.cheap

def gate (G : CostGate D) : CostGate (Option D) where
  slope := fun d => Option.elim d 0 G.slope
  limit := fun d => Option.elim d 0 G.limit
  τ := some G.τ

theorem ok {G : CostGate D} (h : GateOK G S) : GateOK (gate G) S := by
  refine ⟨?_,?_,h.top,h.zero⟩
  · rintro (_|d)
    · change |(0:ℤ)| ≤ 1
      simp
    · exact h.slope d
  · rintro (_|d)
    · change |(0:ℤ)| ≤ S
      simp
    · exact h.limit d

def equiv (t : U.R → ℕ) (x : Fin b → Bool) : U.Cfg x ≃ (lift U t).Cfg x where
  toFun c := ⟨c.rows,c.valid.bal,c.valid.roots,c.valid.exposes⟩
  invFun c := ⟨c.rows,c.valid.bal,c.valid.roots,c.valid.exposes⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem warm (t : U.R → ℕ) (r : U.R) (h : (lift U t).heat r = 0) :
    showTag (t r) = 0 := by
  by_cases h0 : t r = 0
  · simp [showTag,h0]
  · simp [lift,h0] at h

theorem well (t : U.R → ℕ) (hw : Well U K w Z n) (hk : 0 < K) (ht : ∀ r, t r ≤ Z) :
    Well (lift U t) K w Z n where
  size {x} c := hw.size ((equiv t x).symm c)
  heat r := by
    change (if t r = 0 then _ else _) ≤ K
    split
    · exact hw.heat r
    · exact max_le hk (hw.heat r)
  charge r := by
    rintro (_|d)
    · change |-(t r : ℤ)| ≤ (Z:ℤ)
      simpa using (show (t r : ℤ) ≤ (Z:ℤ) by exact_mod_cast ht r)
    · exact hw.charge r d
  records i := by
    refine (Nat.card_le_card_of_injective (fun (r : {r // (lift U t).heat r ≤ i}) => (⟨r.1,?_⟩ : {r // U.heat r ≤ i}))
      (fun x y e => Subtype.ext (congrArg (fun a : {r // U.heat r ≤ i} => a.val) e))).trans (hw.records i)
    exact le_trans (show U.heat r.1 ≤ (lift U t).heat r.1 from by
      simp [lift]; split <;> simp) r.2

theorem mass (t : U.R → ℕ) {q : ℕ} (m : Multiset U.R) :
    (lift U t).mass q m ≤ U.mass q m + q * (m.bind (showTag ∘ t)).card := by
  change (m.map fun (r : U.R) => q ^ (lift U t).heat r).sum ≤ _
  induction m using Multiset.induction_on with
  | empty => simp [Knit.mass]
  | cons r m ih =>
    have cost : q ^ (lift U t).heat r ≤ q ^ U.heat r + q * (showTag (t r)).card := by
      by_cases z : t r=0
      · simp [lift,showTag,z]
      have ht : (showTag (t r)).card = 1 := by simp [showTag,z]
      rw [ht,mul_one]
      change q ^ (if t r = 0 then U.heat r else max 1 (U.heat r)) ≤ _
      rw [ite_eq_right z]
      rcases (U.heat r).eq_zero_or_pos with e|h
      · simp [e]
      · rw [max_eq_right h]
        exact Nat.le_add_right _ _
    simp only [Knit.mass, Multiset.map_cons,Multiset.sum_cons,Multiset.cons_bind,
      Multiset.card_add, Function.comp_apply,mul_add] at *
    omega

theorem some_cost (t : U.R → ℕ) (d : D) (m : Multiset U.R) :
    (lift U t).cost m (some d) = U.cost m d := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  simp [Knit.cost,Multiset.map_tab,Multiset.sum_tab,Finset.sum_apply,lift]

theorem none_nonpos (t : U.R → ℕ) (m : Multiset U.R) :
    (lift U t).cost m none ≤ 0 := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  simp only [Knit.cost,Multiset.map_tab,Multiset.sum_tab,Finset.sum_apply,lift]
  exact Finset.sum_nonpos fun r _ => by simp

/-- Store one external code per row. The last cost coordinate is always
nonpositive, so the added inequality accepts every assembly. -/
theorem reset_marked [Finite D] {rate e : ℕ} (h : Well U K w Z n)
    (hk : 0 < K) (hw : 4 ≤ w) (hb : b ≤ n) (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card (Option D)) ≤ 2^w)
    (t : U.R → ℕ) (ht : ∀ r, t r ≤ Z) :
    ∃ (L : CutDeck b (Option D) rate K)
      (e : ∀ x, L.full.Cfg x ≃ U.Cfg x)
      (f : L.R → Multiset ℕ),
      Ready L w Z n ∧ (∀ r, L.heat r = 0 → f r = 0) ∧ (∀ r, (f r).card ≤ 1) ∧
      ∀ (x) (c : L.full.Cfg x),
        (L.proj.cfg c).rows.bind f = (e x c).rows.bind (showTag ∘ t) ∧
        L.full.weight c.rows = U.weight (e x c).rows ∧
        (∀ d, L.full.cost c.rows (some d) = U.cost (e x c).rows d) ∧
        L.full.cost c.rows none ≤ 0 ∧
        ∀ q, L.full.mass q c.rows ≤ U.mass q (e x c).rows +
          q * ((e x c).rows.bind (showTag ∘ t)).card := by
  obtain ⟨L,⟨p⟩,ready⟩ := reset (well t h hk ht) hw hb sep hsep hc
  let E (x) : L.full.Cfg x ≃ U.Cfg x :=
    (Equiv.ofBijective _ (p.bijective x)).trans (equiv t x).symm
  let f (r : L.R) := if L.heat r = 0 then 0 else showTag (L.charge r none).natAbs
  refine ⟨L,E,f,ready,fun r e => ite_eq_left e,?_,?_⟩
  · intro r
    unfold f
    split
    · simp
    · exact showTag_small _
  intro x c
  let u := c.rows.map p.forget
  change _ = u.bind _ ∧ _ = U.weight u ∧ (∀ d, _ = U.cost u d) ∧ _ ∧
    ∀ q, _ ≤ U.mass q u + q*(u.bind _).card
  refine ⟨?_,(p.weight_map _).symm,?_,?_,?_⟩
  · change (c.rows.map L.proj.forget).bind f = _
    unfold u
    erw [Multiset.bind_map,Multiset.bind_map]
    congr 1
    funext r
    have eq : L.charge (L.proj.forget r) none = -(t (p.forget r):ℤ) := by
      rw [L.proj.charge,← p.charge]
      rfl
    change f (L.proj.forget r) = showTag (t (p.forget r))
    by_cases hot : L.heat (L.proj.forget r) = 0
    · have hc' : (lift U t).heat (p.forget r) = 0 := by rwa [p.heat,← L.proj.heat]
      simp [f,hot,warm t _ hc']
    · simp [f,eq,hot]
  · intro d
    rw [← p.cost_map]
    exact some_cost t d u
  · rw [← p.cost_map]
    exact none_nonpos t u
  · intro q
    rw [← p.mass_map q]
    exact mass t u
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end
