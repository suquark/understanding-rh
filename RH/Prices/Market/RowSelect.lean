module
public import RH.Prices.Layer.StockContract
public import RH.Prices.Interpolate.Normalize

@[expose] public section
/-! A failed purchase has a positive margin. Multiplying each row by a
different bounded positive number need only preserve a positive margin.
This permits one prescribed reference tensor to cost zero or one. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
variable {K S T I : Type} [Field K] {A : Rows K S} {B : Rows K T} {C : Rows K I}

def Margin (A : Rows K S) (a b : Obj K S) (m : ℕ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p in A.rows, (m:ℝ)*p a + δ ≤ p b

def Leads (A : Rows K S) (i : S → T) (B : Rows K T) :=
  ∀ a b m, Margin A a b m → Margin B (Obj.map i a) (Obj.map i b) m

lemma leads {i : S → T} (h : Preserves A.rows i B.rows) : Leads A i B := by
  rintro a b m ⟨d,hd,k⟩
  refine ⟨d,hd,?_⟩
  have u := h.le (.mul (m:ℝ) (.var a)) (.sub (.var b) (.fixed d))
    (k.mono fun _ e => le_sub_iff_add_le.mpr e)
  exact u.mono fun _ e => le_sub_iff_add_le.mp e

lemma Leads.then {i : S → T} {j : T → I} (h : Leads A i B)
    (g : Leads B j C) : Leads A (j ∘ i) C := by
  intro a b m r
  simpa only [Obj.map_map] using g _ _ _ (h a b m r)

lemma restrict (A : Rows K S) {P : Price K S → Prop} (h : ∃ᶠ p in A.rows, P p) :
    ∃ D : Rows K S, D.rows ≤ A.rows ∧ ∀ᶠ p in D.rows, P p := by
  let F := A.rows ⊓ Filter.principal {p | P p}
  have u : F ≤ A.rows := inf_le_left
  refine ⟨⟨F,frequently_iff_neBot.mp h,smaller A.laws u,
      fun x => (A.cap x).imp fun _ k => k.filter_mono u⟩,u,?_⟩
  exact eventually_inf_principal.mpr (Eventually.of_forall fun _ e => e)

lemma leads_sub {D : Rows K S} (h : D.rows ≤ A.rows) : Leads A id D := by
  intro a b m u
  rw [Obj.map_id,Obj.map_id]
  exact u.imp fun _ e => ⟨e.1,e.2.filter_mono h⟩

lemma finalize (A : Rows K S) :
    ∃ D : Rows K S, Settled D.rows id ∧ Preserves A.rows id D.rows := by
  let H := closeRows A.rows id
  have hp : H.NeBot := by
    unfold H
    rw [← map_neBot_iff Prod.fst,projection_eq]
    infer_instance
  let G := H.map Prod.snd
  have valid : Sheet H Prod.snd := by
    apply ShortFit.correct A.laws.zero A.laws.nonneg
    · intro a b ha hb d hd
      filter_upwards [A.laws.mul ha hb] with _ e
      simpa [e] using hd.le
    intro a b ha h d hd
    filter_upwards [A.laws.tx ha h] with _ e
    obtain ⟨z,m,v⟩ := e
    exact ⟨z,m,v.trans (le_add_of_nonneg_right hd.le)⟩
  have old : Preserves A.rows id G := by
    intro r h
    apply eventually_map.mpr
    simpa only [Obj.map_id] using holds h
  have cap (x : Obj K S) : ∃ d : ℝ, ∀ᶠ p in G, p x ≤ d := by
    obtain ⟨d,k⟩ := A.cap x
    have e := old.le (.var x) (.fixed d) k
    refine ⟨d,?_⟩
    simpa only [Line.val,Function.comp_apply,Obj.map_id] using e
  exact ⟨⟨G,inferInstance,valid.mapped,cap⟩,fun r h => eventually_map.mpr
    (settled A.rows id r (fun d hd => eventually_map.mp (h d hd))),old⟩

lemma unitRows (A : Rows K S) (x : Obj K S) :
    ∃ D : Rows K S, Settled D.rows id ∧ Leads A id D ∧
      ∀ᶠ p in D.rows, p x = 0 ∨ p x = 1 := by
  obtain ⟨R,cl,keep⟩ := finalize A
  by_cases pos : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ p in R.rows, ε < p x
  · obtain ⟨ε,he,r⟩ := pos
    obtain ⟨U,sub,up⟩ := restrict R r
    have ht : ∀ᶠ p in U.rows, 0 < p x := up.mono fun _ e => he.trans e
    let f (p : Price K S) (y : Obj K S) := p y / p x
    have law : Sheet U.rows f := by
      constructor
      · filter_upwards [U.laws.zero] with p h
        exact (congrArg (· / p x) h).trans (zero_div _)
      · intro z
        filter_upwards [U.laws.nonneg z,ht] with p h t
        exact div_nonneg h t.le
      · intro y z hy hz
        filter_upwards [U.laws.mul hy hz] with p h
        exact (congrArg (· / p x) h).trans (add_div ..)
      · intro y V hy cert
        filter_upwards [U.laws.tx hy cert,ht] with p h t
        obtain ⟨z,mem,le⟩ := h
        exact ⟨z,mem,div_le_div_of_nonneg_right le t.le⟩
    have cap : Bounded (U.rows.map f) := by
      intro y
      obtain ⟨b,k⟩ := U.cap y
      refine ⟨b/ε,eventually_map.mpr ?_⟩
      filter_upwards [k,U.laws.nonneg y,up] with p hb z u
      exact (div_le_div_of_nonneg_right hb (he.trans u).le).trans
        (div_le_div_of_nonneg_left (z.trans hb) he u.le)
    let V : Rows K S := ⟨U.rows.map f,inferInstance,law.mapped,cap⟩
    have transport : Leads U id V := by
      obtain ⟨b,k⟩ := U.cap x
      obtain ⟨_,hb,hp⟩ := (k.and ht).exists
      rintro a c m ⟨d,hd,h⟩
      rw [Obj.map_id,Obj.map_id]
      refine ⟨d/b,div_pos hd (hp.trans_le hb),eventually_map.mpr ?_⟩
      filter_upwards [k,ht,h] with p hb hpos ok
      have e := div_le_div_of_nonneg_right ok hpos.le
      rw [add_div,mul_div_assoc] at e
      exact (add_le_add le_rfl (div_le_div_of_nonneg_left hd.le hpos hb)).trans e
    obtain ⟨D,exactD,ext⟩ := finalize V
    have v : ∀ᶠ p in V.rows, p x = 1 :=
      eventually_map.mpr (ht.mono fun _ d => div_self d.ne')
    have lo := ext.le (.fixed 1) (.var x) (v.mono fun _ e => e.ge)
    have hi := ext.le (.var x) (.fixed 1) (v.mono fun _ e => e.le)
    refine ⟨D,exactD,(((leads keep).then (leads_sub sub)).then transport).then (leads ext),?_⟩
    filter_upwards [lo,hi] with p l u
    right
    simpa only [Line.val,Function.comp_apply,Obj.map_id] using le_antisymm u l
  refine ⟨R,cl,leads keep,?_⟩
  have zero : ∀ᶠ p in R.rows, p x ≤ 0 := by
    apply cl.le (f:=.var x) (g:=.fixed 0)
    intro ε he
    have h : ¬ ∃ᶠ p in R.rows, ε < p x := fun y => pos ⟨ε,he,y⟩
    simpa [Line.val] using (not_frequently.mp h)
  filter_upwards [zero,R.laws.nonneg x] with p a b
  exact Or.inl (le_antisymm a b)
end FiniteStock
