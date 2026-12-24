module
public import RH.Prices.Layer.StockExtend
public import RH.Prices.Interpolate.Alignment

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock.CubeMean
variable {K I J Y G : Type} [Field K] [Group G]
abbrev Sites (I Y G : Type) := I ⊕ (Y × G)
def row (y : Y) (g : G) : Sites I Y G := .inr (y,g)
def shift (s : G) : Sites I Y G → Sites I Y G := Sum.map id (fun a => (a.1,a.2*s))
def origin (u : Y → G → I) : Sites I Y G → I := Sum.elim id (fun a => u a.1 a.2)

lemma shift_shift (s t : G) : shift t ∘ shift s = (shift (s*t) : Sites I Y G → _) := by
  funext a
  rcases a with i | ⟨y,g⟩ <;> simp [shift,mul_assoc]

def lift (B : Rows K J) (i : I → J) : Rows K I :=
  ⟨_,inferInstanceAs (B.rows.map (fun p x => p (Obj.map i x))).NeBot,
    pull_rows B.laws i,pull_cap B.cap i⟩

lemma through {A : Rows K I} {B : Rows K J} {i : I → J} {T : Type} {k : T → J} {l : I → T}
    (h : Preserves A.rows i B.rows) (e : k ∘ l = i) :
    Preserves A.rows l (lift B k).rows := by
  intro r v
  apply eventually_map.mpr
  filter_upwards [h r v] with p w
  simpa only [Function.comp_apply,Obj.map_map,e] using w

omit [Group G] in
lemma sum_code (s : Finset G) (v : G → Obj K I) :
    ∃ l : Line (Obj K I), ∀ p, l.val p = ∑ j ∈ s, p (v j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.fixed 0,by simp⟩
  | insert j s hj ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨plus (.var (v j)) l,fun p => by simp [Finset.sum_insert hj,plus,hl]⟩

variable [Fintype G]

def Average (B : Rows K (Sites I Y G)) (u : Y → G → I) : Prop :=
  ∀ V : Obj K (Sites I Y G), ∀ᶠ p in B.rows,
    (∑ g : G, p (Obj.map (shift g) V)) ≤
      ∑ g : G, p (Obj.map (Sum.inl ∘ origin u ∘ shift g) V)

lemma Average.push {B : Rows K (Sites I Y G)} {u : Y → G → I} (h : Average B u)
    {C : Rows K J} {i : Sites I Y G → J} (keep : Preserves B.rows i C.rows)
    (V : Obj K (Sites I Y G)) : ∀ᶠ p in C.rows,
    (∑ g : G, p (Obj.map (i ∘ shift g) V)) ≤
      ∑ g : G, p (Obj.map (i ∘ Sum.inl ∘ origin u ∘ shift g) V) := by
  obtain ⟨l,hl⟩ := sum_code Finset.univ (fun g => Obj.map (shift g) V)
  obtain ⟨r,hr⟩ := sum_code Finset.univ (fun g => Obj.map (Sum.inl ∘ origin u ∘ shift g) V)
  have w := keep.le l r (by simpa only [hl,hr] using h V)
  simpa only [hl,hr,Function.comp_apply,Obj.map_map,Function.comp_assoc] using w

variable [Fintype I] [Fintype Y]

/-- Translate every row by the same right multiplier and average halfway.
Because the column permutations act on the left, the orbit sum does not increase. -/
theorem half_step {B : Rows K (Sites I Y G)} {u : Y → G → I} (h : Average B u)
    (s : G) :
    ∃ (C : Rows K (Sites I Y G ⊕ (Y × G))),
      Settled C.rows id ∧ Preserves B.rows Sum.inl C.rows ∧
      Average (lift C (Sum.map Sum.inl id)) u ∧
      C.sees (fun d => ∀ y g, Between d (.inl (row y g)) (.inl (row y (g*s))) (.inr (y,g)) (1/2)) := by
  let a : Y × G → Sites I Y G := Sum.inr
  let b : Y × G → Sites I Y G := fun j => row j.1 (j.2*s)
  let k : Sites I Y G → Sites I Y G ⊕ (Y × G) := Sum.map Sum.inl id
  have ak : Sum.elim id a ∘ k = id := by funext x; cases x <;> rfl
  have bk : Sum.elim id b ∘ k = shift s := by funext x; cases x <;> rfl
  obtain ⟨C,cl,keep,up,pts⟩ := add B a b (1/2) (by norm_num)
  push_cast at up pts
  refine ⟨C,cl,keep,?_,pts.mono (fun _ v y g => v (.inr (y,g)))⟩
  intro V
  apply eventually_map.mpr
  filter_upwards [h.push keep V,eventually_all.mpr (fun g : G => up (Obj.map (k ∘ shift g) V))]
    with p prev now
  let P (g : G) := p (Obj.map (Sum.inl ∘ shift g) V)
  have t : (∑ g : G, p (Obj.map (k ∘ shift g) V)) ≤ ∑ g : G, ((1-1/2)*P g + 1/2*P (g*s)) := by
    refine Finset.sum_le_sum fun g _ => ?_
    simpa only [Obj.map_map,Function.comp_assoc,← Function.comp_assoc (Sum.elim id a) k,
      ← Function.comp_assoc (Sum.elim id b) k,ak,bk,Function.id_comp,shift_shift,P] using now g
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    show (∑ g : G, P (g*s)) = ∑ g, P g from Equiv.sum_comp (Equiv.mulRight s) P] at t
  have w : (∑ g : G, p (Obj.map (k ∘ shift g) V)) ≤ ∑ g : G, P g := by linarith only [t]
  have eq : k ∘ (Sum.inl : I → Sites I Y G) = Sum.inl ∘ Sum.inl := rfl
  simpa only [Obj.map_map,← Function.comp_assoc,eq,k,P] using w.trans prev

end FiniteStock.CubeMean
