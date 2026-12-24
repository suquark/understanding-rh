module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Interpolate.ExactLift
public import RH.Prices.Interpolate.Corners

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K S T : Type} [Field K] {F : Filter (Obj K S → ℝ)}
  {G : Filter (Obj K T → ℝ)} {i : S → T}

lemma Preserves.le (h : Preserves F i G) (a b : Line (Obj K S))
    (ok : ∀ᶠ p in F, a.val p ≤ b.val p) :
    ∀ᶠ q in G, a.val (q ∘ Obj.map i) ≤ b.val (q ∘ Obj.map i) := by
  let r : Patch.Choice (Obj K S) := {{a.sub b}}
  have good : Valid F id r := by
    intro δ hd
    filter_upwards [ok] with p step
    simpa [r,Accept,Patch.Fits] using (sub_nonpos.mpr step).trans hd.le
  filter_upwards [h r good] with q step
  simpa [r,Accept,Patch.Fits,Function.comp_def] using step

lemma mapped (q : Obj K T → ℝ) (a b : S) :
    q (Obj.map i (Raw.edge K a b (Fin 2)).obj) = distTable q (i a) (i b) := by
  rw [← Raw.map_obj, Raw.map_edge]
  rfl

theorem geometry_real [Fintype T] [F.NeBot] (i : S → T) (a b : T → S)
    (ha : Function.LeftInverse a i) (hb : Function.LeftInverse b i)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) (law : Sheet F id) (cap : Bounded F) :
    ∃ G : Filter (Obj K T → ℝ), G.NeBot ∧ Sheet G id ∧ Bounded G ∧
      Settled G id ∧ Preserves F i G ∧
      (∀ y, ∀ᶠ q in G, q y ≤ (1-t)*q (Obj.map i (Obj.map a y)) +
        t*q (Obj.map i (Obj.map b y))) ∧
      ∀ᶠ q in G, IsPseudo (distTable q) ∧
        (∀ l, Between (distTable q) (i (a l)) (i (b l)) l t) ∧
        ∀ l m, distTable q l m ≤ (1-t)*distTable q (i (a l)) (i (a m)) +
          t*distTable q (i (b l)) (i (b m)) := by
  let f : Bool → T → S := fun j => if j then b else a
  let w : Bool → ℝ := fun j => if j then t else 1-t
  have left : ∀ j, Function.LeftInverse (f j) i := by
    intro j
    cases j
    · exact ha
    · exact hb
  have nn : ∀ j, 0 ≤ w j := by
    intro j
    cases j
    · exact sub_nonneg.mpr ht.2
    · exact ht.1
  have one : ∑ j, w j = 1 := by simp [w]
  obtain ⟨G,live,new,cap',settled,old,high⟩ :=
    insert_exact_real i f w left nn one law cap
  have up (y) : ∀ᶠ q in G, q y ≤ (1-t)*q (Obj.map i (Obj.map a y)) +
        t*q (Obj.map i (Obj.map b y)) := by
    filter_upwards [high y] with q h
    simpa [boundReal,w,f,add_comm] using h
  have edges (l m : T) : ∀ᶠ q in G, distTable q l m ≤
      (1-t)*distTable q (i (a l)) (i (a m)) + t*distTable q (i (b l)) (i (b m)) := by
    filter_upwards [up (Raw.edge K l m (Fin 2)).obj] with q h
    simpa only [← Raw.map_obj,Raw.map_edge,distTable] using h
  refine ⟨G,live,new,cap',settled,old,up,?_⟩
  filter_upwards [pseudo new,eventually_all.mpr fun l => eventually_all.mpr (edges l)]
    with q metric both
  refine ⟨metric,fun l => ?_,both⟩
  have lo := both (i (a l)) l
  have hi := both l (i (b l))
  rw [ha _,hb _,metric.self,mul_zero,zero_add] at lo
  rw [ha _,hb _,metric.self,mul_zero,add_zero] at hi
  have tri := metric.triangle (i (a l)) l (i (b l))
  constructor <;> linarith only [lo,hi,tri]

theorem geometry [Fintype T] [F.NeBot] (i : S → T) (a b : T → S)
    (ha : Function.LeftInverse a i) (hb : Function.LeftInverse b i)
    (t : ℚ) (ht : t ∈ Set.Icc 0 1) (law : Sheet F id) (cap : Bounded F) :
    ∃ G : Filter (Obj K T → ℝ), G.NeBot ∧ Sheet G id ∧ Bounded G ∧
      Settled G id ∧ Preserves F i G ∧
      (∀ y, ∀ᶠ q in G, q y ≤ (1-(t:ℝ))*q (Obj.map i (Obj.map a y)) +
        (t:ℝ)*q (Obj.map i (Obj.map b y))) ∧
      ∀ᶠ q in G, IsPseudo (distTable q) ∧
        (∀ l, Between (distTable q) (i (a l)) (i (b l)) l t) ∧
        ∀ l m, distTable q l m ≤ (1-(t:ℝ))*distTable q (i (a l)) (i (a m)) +
          (t:ℝ)*distTable q (i (b l)) (i (b m)) := by
  exact geometry_real i a b ha hb (t:ℝ)
    ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩ law cap

end InsertRows
