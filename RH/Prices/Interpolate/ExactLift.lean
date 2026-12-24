module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Interpolate.Transfer

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch
open ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace InsertRows
variable {K S T : Type} [Field K] {F : Filter (Obj K S → ℝ)}

def Preserves (F : Filter (Obj K S → ℝ)) (i : S → T) (G : Filter (Obj K T → ℝ)) :=
  ∀ r : Patch.Choice (Obj K S), Valid F id r →
    ∀ᶠ q in G, Accept r (fun x => q (Obj.map i x)) 0

def Bounded (F : Filter (Obj K S → ℝ)) :=
  ∀ x, ∃ b : ℝ, ∀ᶠ p in F, p x ≤ b

variable (i : S → T) (f : Bool → T → S) (t : Bool → ℝ)

def mean (y : Obj K T) : Line (Obj K S) :=
  (.sub (.mul (t true) (.var (Obj.map (f true) y)))
    (.mul (-(t false)) (.var (Obj.map (f false) y))))

lemma mean_eval (p : Obj K S → ℝ) (y : Obj K T) :
    (mean f t y).val p = boundReal f t p y := by
  simp [mean,boundReal,sub_eq_add_neg,add_comm]

/-- Insert any finite family of points with two specified retractions.
Each old affine condition and each new price ceiling holds exactly on
request. Every finite conjunction is realized on a common row. -/
theorem insert_exact_real [Finite T] [F.NeBot] (left : ∀ j, Function.LeftInverse (f j) i)
    (nn : ∀ j, 0 ≤ t j) (one : ∑ j, t j = 1)
    (law : Sheet F id) (cap : Bounded F) :
    ∃ G : Filter (Obj K T → ℝ), G.NeBot ∧ Sheet G id ∧ Bounded G ∧
      Settled G id ∧ Preserves F i G ∧
      ∀ y, ∀ᶠ q in G, q y ≤ boundReal f t (q ∘ Obj.map i) y := by
  obtain ⟨L,r,eq,new,matchOld,ceil⟩ := pairs i f t left nn one law cap
  have live : L.NeBot := (map_neBot_iff Prod.fst).mp (eq.symm ▸ (inferInstance : F.NeBot))
  have sub : Tendsto Prod.fst L F := eq.le
  let H := closeRows L Prod.snd
  have hp : H.NeBot := by
    unfold H
    rw [← map_neBot_iff Prod.fst,projection_eq]
    infer_instance
  let G := H.map Prod.snd
  have valid : Sheet H Prod.snd := by
    apply ShortFit.correct (new.eventually (draft_zero r))
      (fun x => new.eventually (r.nonnegative x))
    · exact fun hu hv _ d => new.eventually (r.multiplicative hu hv d)
    exact fun hu e _ d => new.eventually (r.tx hu e d)
  have old : closeAt L Prod.fst (fun z x => z.2 (Obj.map i x)) := matchOld
  have keep : Preserves F i G := by
    intro c h
    exact eventually_map.mpr (exact_old (F:=L) (B:=Prod.snd) (Obj.map i) old
      (fun _ he => sub.eventually (h _ he)))
  have high (y) : ∀ᶠ q in G, q y ≤ boundReal f t (q ∘ Obj.map i) y := by
    let rhs := (mean f t y).subst (fun x => .var (Obj.map i x))
    have eval (q : Obj K T → ℝ) : rhs.val q = boundReal f t (q ∘ Obj.map i) y := by
      unfold rhs
      rw [Line.val_subst,← mean_eval]
      rfl
    let c : Patch.Choice (Obj K T) := {{(Line.var y).sub rhs}}
    have ok : Valid L Prod.snd c := by
      intro d hd
      filter_upwards [ceil y _ (half_pos hd),closeLine old (mean f t y) (half_pos hd)]
        with z h a
      simp only [mean_eval,abs_le] at a
      have le : z.2 y - rhs.val z.2 ≤ d := by
        rw [eval]
        change z.2 y - boundReal f t (fun x => z.2 (Obj.map i x)) y ≤ d
        linarith only [h,a.1]
      simpa [c,Accept,Patch.Fits] using le
    exact eventually_map.mpr ((holds ok).mono fun z h => by
      rw [← eval]
      simpa [c,Accept,Patch.Fits] using h)
  refine ⟨G,(map_neBot_iff _).2 hp,valid.mapped,?_,?_,keep,high⟩
  · intro y
    choose b cap' using cap
    refine ⟨boundReal f t b y + 2,eventually_map.mpr ?_⟩
    filter_upwards [over.eventually (ceil y 1 zero_lt_one),close zero_lt_one,
      over.eventually (sub.eventually (eventually_all.mpr (fun j => cap' (Obj.map (f j) y))))]
        with z a h e
    have u : boundReal f t z.1.1 y ≤ boundReal f t b y :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (e j) (nn j)
    linarith only [u,a,(abs_le.mp (h y)).2]
  intro c hc
  exact eventually_map.mpr (settled L Prod.snd c (fun d e => eventually_map.mp (hc d e)))

end InsertRows
