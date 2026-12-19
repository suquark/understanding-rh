module
public import RH.Prices.Transit.Board
public import RH.Tensor.Wires.Broadcast

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open Finset
variable {K S T : Type} [Field K]

variable {ι : Type} [Fintype ι] {r b : Cube.Batch}

local notation "Trial" => Cube.Checked.HeldCase

lemma accept_near {c : Trial K ι} {p : Price K (Boundary ι r)}
    (h : Pass (c.outline r) p) :
    LocalNet c.v (distTable p) ∧
    ∀ W ∈ c.tests, r.h * p (Obj.map (far r) W.1) ≤ W.2 + 1/16 := by
  let V := fun x : Boundary ι r × Direction ι => (x.1, remote r x.2)
  let E := fun x : BP ι (r.side+1) × ι =>
    (Raw.edge K (anchor r x.1.val) (anchor r (x.1.val + step x.2 1)) (Fin 2)).obj
  let ceiling := fun x => (E x, dist (refPos r c.v (anchor r x.1.val))
    (refPos r c.v (anchor r (x.1.val + step x.2 1))))
  let shift := fun W : Obj K ι × ℝ => (Obj.map (far r) W.1, (r.n:ℝ) * W.2)
  let ε := stepError ι r
  have small : ε ≤ r.h^3 := div_le_self (pow_pos r.hpos _).le (by simp)
  have pairs := h.1
  have caps := h.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x i hx
    have hx' : x ∈ box ι (r.side + 1) :=
      mem_box.mpr fun j => (Nat.le_add_right ..).trans (mem_box.mp hx j)
    let z : BP ι (r.side+1) × ι := (⟨x,hx'⟩,i)
    have k : distTable p (anchor r x) (anchor r (x+step i 1)) ≤
        dist (refPos r c.v (anchor r x)) (refPos r c.v (anchor r (x+step i 1))) + ε :=
      (caps (ceiling z) (List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨z,by simp,rfl⟩))))
    rw [ref_anchor _ hx',ref_anchor _ hx,dist_pos_step,
      Nat.cast_one,one_div,r.inv_side] at k
    exact k
  · intro a i
    exact (pairs (V (a,i)) (List.mem_map.mpr ⟨(a,i),by simp,rfl⟩)).trans small
  · intro W hW
    have q := caps (shift W) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨W,c.mem_columns.mpr hW,rfl⟩)))
    have u : p (Obj.map (far r) W.1) ≤ (r.n:ℝ) * W.2 + ε := q
    have h := mul_le_mul_of_nonneg_left u r.hpos.le
    rw [mul_add,← mul_assoc,mul_comm r.h (r.n:ℝ),r.n_mul_h,one_mul] at h
    have hs : 2*r.h ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast r.two_le :
      (2:ℝ) ≤ r.n) r.hpos.le).trans r.n_mul_h.le
    have ht : r.h * ε ≤ 1/16 := calc
      r.h * ε ≤ r.h * r.h^3 := mul_le_mul_of_nonneg_left small r.hpos.le
      _ = r.h^4 := by ring
      _ ≤ (1/2:ℝ)^4 := pow_le_pow_left₀ r.hpos.le (by linarith only [hs]) _
      _ = 1/16 := by norm_num
    exact h.trans (add_le_add le_rfl ht)

lemma star (R : Rows K S) [Fintype T] (g : T → S) (a : S) :
    ∀ᶠ p in R.rows, label p g ≤ ∑ j, distTable p a (g j) := by
  filter_upwards [R.laws.res (FiniteMirror.Direct.broadcast a g),
    rowProd R univ (fun j => (Raw.edge K (g j) a (Fin 2)).obj)
      (fun _ _ => Raw.edge_ne _ _ _ _)] with p h e
  refine h.trans (e.trans_le ?_)
  exact le_of_eq (sum_congr rfl fun j _ => congrArg p (Raw.edge_symm ..))

lemma dist_label (R : Rows K S) [Finite T] (g : T → S) (x y : T) :
    ∀ᶠ p in R.rows, distTable p (g x) (g y) ≤ label p g := by
  unfold distTable
  rw [Raw.edge_label]
  apply sublabel
  rintro _ ⟨(_|_),rfl⟩
  · exact ⟨x,rfl⟩
  · exact ⟨y,rfl⟩

lemma pin_range (c : Trial K ι) (R : Rows K (Boundary ι r)) (i : Cell ι r) :
    ∀ᶠ p in R.rows, Pass (c.outline r) p →
      label p (pins i) ≤ r.h^2 * (Fintype.card (Corner ι) * (extent c.v + 1)) := by
  filter_upwards [star R (pins i) (anchor r i.val),R.meaning] with p h d pass
  let := d.space
  have net : Net c.v (id : Boundary ι r → _) := (accept_near pass).1
  refine h.trans ?_
  calc
    _ ≤ ∑ _ : Corner ι, (r.h^2 * (extent c.v + 1)) := by
      refine sum_le_sum fun z _ => ?_
      refine (net.travel i.val z.val (pins_mem i z) z.property).trans ?_
      rw [Nat.cast_one,one_mul]
      gcongr
      exact r.h_le
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]

lemma close (c : Trial K ι) (A : Rows K (Sites ι r b)) :
    ∀ᶠ p in A.rows, Pass (c.outline r) (p ∘ Obj.map Sum.inl) →
      p (scaffold K ι r b).obj ≤ (J ι r b:ℝ)*(baseline (p ∘ Obj.map Sum.inl) + c.γ) →
      ∀ x : Hidden ι r b, distTable p (.inr x) (.inl (mark r b x.val)) ≤ r.h^2*c.allowance := by
  have one (x : Hidden ι r b) :
      ∀ᶠ p in A.rows, Pass (c.outline r) (p ∘ Obj.map Sum.inl) →
        p (scaffold K ι r b).obj ≤ (J ι r b:ℝ)*(baseline (p ∘ Obj.map Sum.inl) + c.γ) →
        distTable p (.inr x) (.inl (mark r b x.val)) ≤ r.h^2*c.allowance := by
    let i : Cell ι r := ⟨_,cell_box b.pos x.2⟩
    filter_upwards [width_gap A,cutAll.mp (pin_range c (cutRows A Sum.inl) i),
      dist_label A (span b i) (.inr ⟨x,rfl⟩) (.inl boxZero)] with p cost bound edge pass paid
    have w : label p (span b i) ≤ r.h^2 * c.allowance := by
      rw [Cube.Checked.HeldCase.allowance,mul_add]
      exact (sub_le_iff_le_add'.mp (cost paid i)).trans (add_le_add (bound pass) le_rfl)
    change distTable p _ (.inl (anchor r i.val)) ≤ _
    rw [← pins_zero]
    exact edge.trans w
  filter_upwards [eventually_all.mpr one] with _ h m e x using h x m e

lemma shifted (r b : Cube.Batch) (A : Rows K S) (a : Boundary ι r → S) :
    ∀ᶠ p in A.rows, ∀ y ∈ box ι b.n,
      p (Obj.map (fill b a (fun x => a (mark r b (x+y)))) (scaffold K ι r b).obj) ≤
      (J ι r b:ℝ) * p (Obj.map a (pinTable K ι r)) := by
  refine (eventually_all_finset (box ι b.n)).mpr fun y hy => ?_
  let j := fill b a (fun x => a (mark r b (x+y)))
  have sub (c : Cell ι r) : Set.range (j ∘ span b c) ⊆ Set.range (a ∘ pins c) := by
    rintro _ ⟨z|x,rfl⟩
    · exact ⟨z,rfl⟩
    obtain ⟨z,hz,eq⟩ := cell_add b.pos x.val.val hy
    refine ⟨⟨z,hz⟩,?_⟩
    change a (anchor r (c.val+z)) = a (anchor r (cell b.n (x.val.val+y)))
    rw [eq,x.property]
  filter_upwards [cutAll.mp (expense_le (cutRows A j)),cutAll.mp (pin_cost (cutRows A a)),
    eventually_all.mpr fun c => sublabel A (sub c)] with p e l all
  change (p ∘ Obj.map j) _ ≤ (J ι r b:ℝ) * (p ∘ Obj.map a) (pinTable K ι r)
  rw [l]
  have h : (p ∘ Obj.map j) ∘ Obj.map Sum.inl = p ∘ Obj.map a := by
    funext x
    rw [Function.comp_apply,Function.comp_apply,Obj.map_map]
    rfl
  rw [h] at e
  exact e fun c => by rw [label_map,label_map]; exact all c

end FiniteStock
