import RH.Prices.Interpolate.Alignment
import RH.Geometry.Reflection.Comparisons.FitMeter
import RH.Geometry.Reflection.Comparisons.FitMax
universe u
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
variable {K S : Type} [Field K]

open ShortMirror (Meter differences readings scored_join overhead)

def width (q : Obj K S → ℝ) (A : Finset S) :=
  q (Raw.label K (Subtype.val : A → S) (Fin 2)).obj

lemma label {I : Type} [Finite I] {F : Filter (Obj K S → ℝ)}
    (law : Sheet F id) (f : I → S) (A : Finset S) (ha : Set.range f = A) :
    ∀ᶠ p in F, p (Raw.label K f (Fin 2)).obj = width p A := by
  have eq : Set.range f = Set.range (Subtype.val : A → S) := by simp [ha]
  filter_upwards [law.res (Raw.label_drop (K:=K) (X:=Fin 2) eq.subset),
    law.res (Raw.label_drop (K:=K) (X:=Fin 2) eq.symm.subset)] with p l r
  exact le_antisymm l r

section
variable {K S I : Type} [Field K] [Nonempty S] [Fintype S] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1300000 in
theorem gates (g : S → Plane) (a : Obj K S) (na : a ≠ 0) {R : ℝ} (ha : 0 < R)
    (v : I → Obj K S) (hv : ∀ i, v i ≠ 0) (k : ℕ) (w : I → ℝ)
    (m : I → ℕ) (lo : ∀ i, (m i:ℝ)*R ≤ k*w i) (hi : ∀ i, k*w i ≤ (m i+2:ℝ)*R) :
    ∃ x y : Obj K S, x ≠ 0 ∧ y ≠ 0 ∧
      (∀ {Ω : Type u} {G : Filter Ω} (J : Ice G K),
        (∀ᶠ t in G, J.score t (Obj.map g a) = R) →
        (∀ i, ∀ᶠ t in G, J.score t (Obj.map g (v i)) = w i) →
        ∀ᶠ t in G, J.score t (Obj.map g y) - J.score t (Obj.map g x) ≤
          2*R + Nat.clog 2 (Fintype.card (Option (I × Bool))) * Flat.width (Finset.univ.image g)) ∧
      ∀ {Ω : Type*} {F : Filter Ω} {p : Ω → Obj K S → ℝ}, Sheet F p →
        ∀ᶠ q in F, p q x ≤ p q y ∧
        (p q a = R → ∀ i, (k:ℝ)*|p q (v i) - w i| ≤ p q y - p q x) := by
  let b i := (v i)^k * a^(m i)
  let x := ∏ i, b i
  let rest (i : I) := ∏ j ∈ Finset.univ.erase i, b j
  have bn (i : I) : b i ≠ 0 := mul_ne_zero (pow_ne_zero _ (hv _)) (pow_ne_zero _ na)
  have nx : x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => bn i
  let f : Option (I × Bool) → Obj K S
    | none => x
    | some (i,true) => rest i * v i^(2*k)
    | some (i,false) => rest i * a^(2*m i + 2)
  obtain ⟨y,h,bound⟩ := scored_join.{u} g f
  refine ⟨x,y,nx,(h none).ne nx,?_,?_⟩
  · intro Ω G J ra rv
    let p := fun t x => J.score t (Obj.map g x)
    have each (i) : ∀ᶠ t in G, p t (f (some (i,true))) - p t x = k*p t (v i) - m i * p t a ∧
        p t (f (some (i,false))) - p t x = (m i+2:ℝ)*p t a - k*p t (v i) :=
      differences (readings J g) na hv k m i
    have upper (j : Option (I × Bool)) : ∀ᶠ t in G, p t (f j) - p t x ≤ 2*R := by
      rcases j with _|⟨i,_|_⟩
      · exact Eventually.of_forall fun t => by rw [show f none = x from rfl,sub_self]; positivity
      · filter_upwards [each i,ra,rv i] with t e u h
        change p t a = R at u
        change p t (v i) = w i at h
        rw [e.2,u,h]
        linarith only [lo i]
      · filter_upwards [each i,ra,rv i] with t e u h
        change p t a = R at u
        change p t (v i) = w i at h
        rw [e.1,u,h]
        linarith only [hi i]
    filter_upwards [eventually_all.mpr upper,bound J] with t l ⟨i,c⟩
    have e := l i
    unfold p at e
    linarith only [e,c]
  intro Ω F p law
  have meter : Meter F p := ⟨law.mul,fun {x} _ n => law.pow x n⟩
  have each (i) : ∀ᶠ q in F, p q a = R →
      (k:ℝ)*|p q (v i) - w i| ≤ p q y - p q x := by
    filter_upwards [differences meter na hv k m i,law.res (h (some (i,true))),
      law.res (h (some (i,false)))] with q eq upper lower
    intro e
    change p q (f (some (i,true))) - p q x = (k:ℝ)*p q (v i) - (m i:ℝ)*p q a ∧
      p q (f (some (i,false))) - p q x = (m i + 2:ℝ)*p q a - (k:ℝ)*p q (v i) at eq
    rw [e] at eq
    rw [← abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),← abs_mul,abs_le]
    constructor <;> linarith only [lo i,hi i,eq.1,eq.2,upper,lower]
  filter_upwards [law.res (h none),eventually_all.mpr each] with q e price
  exact ⟨e,fun eq i => price i eq⟩
end

open FiniteMirror.SingleFlag

set_option maxHeartbeats 1400000 in
theorem displayed [DecidableEq S] (K : Type) [Field K] {a b : Plane}
    (ha : 0 < dist a b) (s : Finset (Finset Plane)) (k : ℕ)
    {cells : Finset S} (send : Plane → S) (marked : ∀ x : Slot s, send (place a b s x) ∈ cells) :
    ∃ x y : Obj K Plane, x ≠ 0 ∧ y ≠ 0 ∧ Placed cells (Obj.map send x) ∧ Placed cells (Obj.map send y) ∧
      (∀ {Ω : Type u} {G : Filter Ω} (J : Ice G K), ∀ᶠ t in G,
        J.score t y - J.score t x ≤ overhead a b s) ∧
      ∀ {X : Type} [DecidableEq X] {F : Filter (Obj K X → ℝ)},
        Sheet F id → ∀ f : Plane → X, ∀ᶠ q in F,
        q (Obj.map f x) ≤ q (Obj.map f y) ∧
        (distTable q (f a) (f b) = dist a b → ∀ A ∈ s,
          (k:ℝ)*|width q (A.image f) - Flat.width A| ≤ q (Obj.map f y) - q (Obj.map f x)) := by
  let U := Slot s
  let i := place a b s
  let u : U := .inl false
  let v : U := .inl true
  have : Nonempty U := ⟨u⟩
  let f (A : s) (x : A.val) : U := .inr ⟨A,x⟩
  let table (A : s) := (Raw.label K (f A) (Fin 2)).obj
  let anchor := (Raw.edge K u v (Fin 2)).obj
  choose estimates ok using fun A : s => rounded (k*Flat.width A.val/dist a b)
  let m (A : s) := lower (estimates A)
  have lo (A : s) : (m A:ℝ)*dist a b ≤ k*Flat.width A.val :=
    (le_div_iff₀ ha).mp (under (ok A) (div_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (width_pos _)) ha.le))
  have hi (A : s) : k*Flat.width A.val ≤ (m A+2:ℝ)*dist a b := by
    apply (div_le_iff₀ ha).mp
    simpa only [m,above,Nat.cast_add,Nat.cast_ofNat] using (room (ok A)).le
  obtain ⟨x,y,nx,ny,c,h⟩ := gates.{u} i anchor (Raw.edge_ne _ _ _ _) ha table
    (fun _ => Raw.label_ne _ _ _) k (fun A : s => Flat.width A.val) m lo hi
  have wire : Obj.map i anchor = (Raw.edge K a b (Fin 2)).obj := by
    unfold anchor
    rw [← Raw.map_obj,Raw.map_edge]
    rfl
  have tag (A : s) : Obj.map i (table A) =
      (Raw.label K (Subtype.val : A.val → Plane) (Fin 2)).obj := by
    unfold table
    rw [← Raw.map_obj,Raw.map_label]
    rfl
  refine ⟨Obj.map i x,Obj.map i y,by simpa using nx,by simpa using ny,
    by rw [Obj.map_map]; exact Placed.names x (send ∘ i) marked,
    by rw [Obj.map_map]; exact Placed.names y (send ∘ i) marked,?_,?_⟩
  · intro Ω G J
    exact c J (by rw [wire]; exact J.score_edge a b) (fun A => by rw [tag]; exact J.score_label A.val)
  intro X _ F law g
  have pin : Obj.map (g ∘ i) anchor = (Raw.edge K (g a) (g b) (Fin 2)).obj := by
    rw [← Obj.map_map,wire,← Raw.map_obj,Raw.map_edge]
  have read (A : s) : ∀ᶠ q in F,
      q (Obj.map (g ∘ i) (table A)) = width q (A.val.image g) := by
    rw [← Obj.map_map,tag,← Raw.map_obj,Raw.map_label]
    exact label law _ _ (by ext j; simp [eq_comm])
  filter_upwards [h (law.pull (g ∘ i)),eventually_all.mpr read] with q ok eval
  simp only [id_eq,pin] at ok
  simp only [Obj.map_map]
  refine ⟨ok.1,fun qa A ha' => ?_⟩
  have k := ok.2 qa ⟨A,ha'⟩
  rw [eval] at k
  exact k

end FiniteReflection
