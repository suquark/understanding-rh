module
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

variable (i : S → T) (f : Bool → T → S) (t : Bool → ℚ)

def mean (y : Obj K T) : Line (Obj K S) :=
  (.sub (.mul (t true:ℝ) (.var (Obj.map (f true) y)))
    (.mul (-(t false:ℝ)) (.var (Obj.map (f false) y))))

lemma mean_eval (p : Obj K S → ℝ) (y : Obj K T) :
    (mean f t y).val p = bound f t p y := by
  simp [mean,bound,sub_eq_add_neg,add_comm]

/-- Insert any finite family of points with two specified retractions.
Each old affine condition and each new price ceiling holds exactly on
request. Every finite conjunction is realized on a common row. -/
theorem insert_exact [Finite T] [F.NeBot] (left : ∀ j, Function.LeftInverse (f j) i)
    (nn : ∀ j, 0 ≤ t j) (one : ∑ j, t j = 1)
    (law : Sheet F id) (cap : Bounded F) :
    ∃ G : Filter (Obj K T → ℝ), G.NeBot ∧ Sheet G id ∧ Bounded G ∧
      Settled G id ∧ Preserves F i G ∧
      ∀ y, ∀ᶠ q in G, q y ≤ bound f t (q ∘ Obj.map i) y := by
  obtain ⟨L,live,sub,new,matchOld,ceil⟩ := pairs i f t left nn one law cap
  let H := closeRows L Prod.snd
  have hp : H.NeBot := by
    unfold H
    rw [← map_neBot_iff Prod.fst,projection_eq]
    infer_instance
  let G := H.map Prod.snd
  have valid : Sheet H Prod.snd := by
    apply ShortFit.correct new.zero new.nonneg
    · intro a b ha hb d hd
      filter_upwards [new.mul ha hb] with _ e
      simpa [e] using hd.le
    intro a b ha h d hd
    filter_upwards [new.tx ha h] with _ e
    obtain ⟨z,m,v⟩ := e
    exact ⟨z,m,v.trans (le_add_of_nonneg_right hd.le)⟩
  have old : closeAt L Prod.fst (fun z x => z.2 (Obj.map i x)) := matchOld
  have keep : Preserves F i G := by
    intro r h
    exact eventually_map.mpr (exact_old (F:=L) (B:=Prod.snd) (Obj.map i) old
      (fun _ he => sub.eventually (h _ he)))
  have high (y) : ∀ᶠ q in G, q y ≤ bound f t (q ∘ Obj.map i) y := by
    let rhs := (mean f t y).subst (fun x => .var (Obj.map i x))
    have eval (q : Obj K T → ℝ) : rhs.val q = bound f t (q ∘ Obj.map i) y := by
      unfold rhs
      rw [Line.val_subst,← mean_eval]
      rfl
    have exactBound : ∀ᶠ z in H, z.2 y ≤ rhs.val z.2 := by
      apply (settled L Prod.snd).le (f:=.var y) (g:=rhs)
      intro d hd
      have small : 0 < d/4 := by positivity
      have chase : closeAt H (fun z x => z.1.2 (Obj.map i x)) (fun z x => z.2 (Obj.map i x)) :=
        fun x _ he => (close he).mono fun _ a => a (Obj.map i x)
      filter_upwards [over.eventually (ceil y _ small),close small,
        over.eventually (closeLine old (mean f t y) small),closeLine chase (mean f t y) small]
          with z h a b c
      have ha := (abs_le.mp (a y)).2
      simp only [mean_eval,abs_le] at b c
      change z.2 y ≤ rhs.val z.2 + d
      rw [eval]
      change z.2 y ≤ bound f t (fun x => z.2 (Obj.map i x)) y + d
      linarith only [ha,h,b.1,c.1]
    exact eventually_map.mpr (exactBound.mono fun z h => h.trans_eq (eval _))
  refine ⟨G,(map_neBot_iff _).2 hp,valid.mapped,?_,?_,keep,high⟩
  · intro y
    have price (x) : ∃ b : ℝ, ∀ᶠ q in G, q (Obj.map i x) ≤ b := by
      obtain ⟨b,hb⟩ := cap x
      let c : Patch.Choice (Obj K S) := {{(Line.var x).sub (.fixed b)}}
      have ok : Valid F id c := by
        intro d hd
        filter_upwards [hb] with p h
        simpa [c,Accept,Patch.Fits] using (sub_nonpos.mpr h).trans hd.le
      exact ⟨b,(keep c ok).mono fun q h => by simpa [c,Accept,Patch.Fits] using h⟩
    choose b cap' using price
    refine ⟨bound f t b y,?_⟩
    filter_upwards [high y,eventually_all.mpr (fun j => cap' (Obj.map (f j) y))] with q a h
    exact a.trans (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h j) (by exact_mod_cast nn j))
  intro c hc
  exact eventually_map.mpr (settled L Prod.snd c (fun d e => eventually_map.mp (hc d e)))

end InsertRows
