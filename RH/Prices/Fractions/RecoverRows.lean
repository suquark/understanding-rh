module
public import RH.Prices.Fractions.AffTests

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable {A : Rows K I} {B : Rows K J}

lemma Rows.meaning [Fintype I] (A : Rows K I) : A.sees IsPseudo := pseudo A.laws

lemma Rows.upper (A : Rows K I) (x y : I) :
    ∃ b : ℝ, A.sees (fun d => d x y ≤ b) := A.cap _

lemma Rows.diameter [Fintype I] (A : Rows K I) :
    ∃ b : ℝ, 0 < b ∧ A.sees fun d => ∀ x y, d x y ≤ b := by
  choose b h using A.upper
  let M := 1+∑ x, ∑ y, |b x y|
  have nn (x) : 0 ≤ ∑ y, |b x y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M,add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun x _ => nn x),?_⟩
  filter_upwards [eventually_all.mpr fun x => eventually_all.mpr (h x)] with p t x y
  exact ((t x y).trans (le_abs_self _)).trans ((Finset.single_le_sum
    (f:=fun j => |b x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans
    ((Finset.single_le_sum (f:=fun a => ∑ j, |b a j|) (fun z _ => nn z)
      (Finset.mem_univ x)).trans (le_add_of_nonneg_left zero_le_one)))

lemma Rows.dNonneg {d : Distance I} (m : IsPseudo d) (x y : I) : 0 ≤ d x y := by
  linarith only [m.comm y x,m.triangle x y x,m.self x]

def Rows.refine (A : Rows K I) {P : Distance I → Prop}
    (h : ∃ᶠ p in A.rows, P (distTable p)) : Rows K I where
  rows := A.rows ⊓ Filter.principal {p | P (distTable p)}
  live := frequently_iff_neBot.mp h
  laws := smaller A.laws inf_le_left
  cap x := (A.cap x).imp fun _ u => u.filter_mono inf_le_left

lemma Rows.here {P : Distance I → Prop} (h : ∃ᶠ p in A.rows, P (distTable p)) :
    (A.refine h).sees P :=
  (show ∀ᶠ p in Filter.principal {p | P (distTable p)}, P (distTable p)
    from eventually_principal.mpr fun _ h => h).filter_mono inf_le_right

lemma Rows.more {P Q : Distance I → Prop} (h : ∃ᶠ p in A.rows, P (distTable p))
    (v : A.sees Q) : (A.refine h).sees Q := v.filter_mono inf_le_left

/-- Normalize the distances, or read only a list of selected sites. -/
def Rows.read (A : Rows K I) (i : J → I) (c : ℝ) (hc : 0 ≤ c) : Rows K J where
  rows := A.rows.map (fun p x => c*p (Obj.map i x))
  live := inferInstance
  laws := ((A.laws.pull i).scale c hc).mapped
  cap x := by
    obtain ⟨b,h⟩ := A.cap (Obj.map i x)
    exact ⟨c*b,eventually_map.mpr (h.mono fun _ u => mul_le_mul_of_nonneg_left u hc)⟩

lemma Rows.read_iff {i : J → I} {c : ℝ} {hc : 0 ≤ c} {P : Distance J → Prop} :
    (A.read i c hc).sees P ↔ A.sees (fun d => P (fun a b => c*d (i a) (i b))) := by
  unfold Rows.sees Rows.read
  rw [eventually_map]
  have eq (p : Obj K I → ℝ) :
      distTable (fun x => c*p (Obj.map i x)) = fun a b => c*distTable p (i a) (i b) :=
    funext fun a => funext fun b => congrArg (c*·) (mapped p a b)
  simp only [eq]

/-- A group of tables corresponding to finer and finer finite requests. -/
theorem combine {V : Type*} {s : Filter V} [s.NeBot]
    (g : V → Rows K I) (cap : ∀ x, ∃ b : ℝ, ∀ᶠ j in s, ∀ᶠ p in (g j).rows, p x ≤ b) :
    ∃ A : Rows K I, ∀ P : Distance I → Prop, A.sees P ↔ ∀ᶠ j in s, (g j).sees P := by
  let H := Filter.bind s fun j => (g j).rows
  have live : H.NeBot := by
    constructor
    intro w
    have bad : ∀ᶠ _ in H, False := by rw [w]; simp
    obtain ⟨_,e⟩ := (eventually_bind.mp bad).exists
    exact e.exists.choose_spec
  have step (P : (Obj K I → ℝ) → Prop) (h : ∀ j, ∀ᶠ p in (g j).rows, P p) :
      ∀ᶠ p in H, P p := eventually_bind.mpr (Eventually.of_forall h)
  have full : Sheet H id := ⟨step _ fun j => (g j).laws.zero,
    fun x => step _ fun j => (g j).laws.nonneg x,
    fun a b => step _ fun j => (g j).laws.mul a b,
    fun x c => step _ fun j => (g j).laws.tx x c⟩
  exact ⟨⟨H,live,full,fun x => (cap x).imp fun _ h => eventually_bind.mpr h⟩,fun _ => eventually_bind⟩

/-- Correct simultaneously on each requested finite set of affine tests. -/
theorem Rows.corrected (A : Rows K I) :
    ∃ B : Rows K I, Sharp B ∧ Keeps A id B ∧
    ∀ a b : Distance I → ℝ, LinearTest a → LinearTest b →
      (∀ δ : ℝ, 0 < δ → A.sees (fun d => a d ≤ b d + δ)) →
       B.sees (fun d => a d ≤ b d) := by
  let H := closeRows A.rows id
  have alive : H.NeBot := by
    unfold H
    rw [← map_neBot_iff Prod.fst,projection_eq]
    infer_instance
  have full : Sheet H Prod.snd := by
    apply ShortFit.correct A.laws.zero A.laws.nonneg
    · intro x y nx ny ε he
      filter_upwards [A.laws.mul nx ny] with _ r
      simpa [r] using he.le
    intro x m hx c ε he
    filter_upwards [A.laws.tx hx c] with _ r
    obtain ⟨y,h,e⟩ := r
    exact ⟨y,h,e.trans (le_add_of_nonneg_right he.le)⟩
  let G := H.map Prod.snd
  have bounded : Bounded G := by
    intro x
    obtain ⟨b,h⟩ := A.cap x
    refine ⟨b+1,eventually_map.mpr ?_⟩
    filter_upwards [over.eventually h,close (A:=id) zero_lt_one] with z h0 e
    have le : z.2 x-z.1 x ≤ 1 := (abs_le.mp (e x)).2
    linarith only [h0,le]
  let B : Rows K I := ⟨G,inferInstance,full.mapped,bounded⟩
  have done : Settled B.rows id := fun c h =>
    eventually_map.mpr (settled A.rows id c (fun d e => eventually_map.mp (h d e)))
  have sharpB := sharp_of_settled done
  have keep : Keeps A id B := by
    apply preserves_dist
    intro r h
    have z : ∀ᶠ p in G, Accept r p 0 := eventually_map.mpr (holds h)
    simpa [B,G,Obj.map_id] using z
  refine ⟨B,sharpB,keep,fun a b ha hb e => sharpB a b ha hb fun δ hd => ?_⟩
  exact keep a (fun d => b d + δ) ha (hb.add (.const δ)) (e δ hd)

end InsertRows
