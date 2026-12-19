module
public import RH.Prices.Program.H17Passage

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter HeightCount GridApprox Book Schedule Tensor.Tropical.Units
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows

variable {K : Type} [Field K]
open TensorHeight.Panel TensorHeight.Checked OneTarget
namespace Plan
variable {J : Type} (f : J → Plane)

/-- Every live left item has a live right answer, with cost at most a.
The answer may depend on the item and on the row being read. -/
def bound (p : Table K) (L R : Menu K J) (a : ℝ) :=
  ∀ x ∈ L, x ≠ 0 → ∃ y ∈ R, y ≠ 0 ∧ p (Obj.map f x) - p (Obj.map f y) ≤ a

lemma same (p : Table K) (L : Menu K J) : bound f p L L 0 :=
  fun x m n => ⟨x,m,n,(sub_self _).le⟩

def joint (L R : Menu K J) :
    Plan fun p => ∀ x ∈ L, ∀ y ∈ R, x ≠ 0 → y ≠ 0 →
      p (Obj.map f (x*y)) = p (Obj.map f x) + p (Obj.map f y) := by
  refine (all fun x : L => all fun y : R => mul (Obj.map f x.val) (Obj.map f y.val)).thenDo
    fun p laws x hx y hy nx ny => ?_
  rw [map_mul]
  exact laws ⟨x,hx⟩ ⟨y,hy⟩ ((Obj.map_eq_zero _ _).not.mpr nx) ((Obj.map_eq_zero _ _).not.mpr ny)

def add (L R X Y : Menu K J) :
    Plan fun p => ∀ {a b}, bound f p L R a → bound f p X Y b → bound f p (L*X) (R*Y) (a+b) := by
  refine ((joint f L X).both (joint f R Y)).thenDo fun p h a b u v => ?_
  rintro _ ⟨x,hx,y,hy,rfl⟩ n
  obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp n
  obtain ⟨z,hz,nz,i⟩ := u x hx nx
  obtain ⟨w,hw,nw,j⟩ := v y hy ny
  refine ⟨_,Menu.mul_mem hz hw,mul_ne_zero nz nw,?_⟩
  rw [h.1 x hx y hy nx ny,h.2 z hz w hw nz nw,add_sub_add_comm]
  exact add_le_add i j

def times (L R : Menu K J) (n : ℕ) :
    Plan fun p => ∀ {a}, bound f p L R a → bound f p (L^n) (R^n) (n*a) := by
  induction n with
  | zero => exact simple fun p _ _ => by simpa using same f p 1
  | succ n ih =>
    refine (ih.both (add f (L^n) (R^n) L R)).thenDo fun p h a u => ?_
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact h.2 (h.1 u) u

/-- A repeated alternative is a power of one item. No mixed words are tested. -/
def repeated (L R : Menu K J) (n : ℕ) :
    Plan fun p => bound f p L R 0 → bound f p (repeatRows L n) (R^n) 0 := by
  refine ((all fun x : L => power (Obj.map f x.val) n).both
    (all fun y : R => power (Obj.map f y.val) n)).thenDo fun p h u => ?_
  rintro _ ⟨x,hx,rfl⟩ live
  by_cases nx : x = 0
  · rcases n with _ | n
    · exact ⟨1,by simp,one_ne_zero,by simp⟩
    · simp [nx] at live
  obtain ⟨y,hy,ny,le⟩ := u x hx nx
  refine ⟨_,Menu.pow_mem hy n,pow_ne_zero _ ny,?_⟩
  rw [map_pow,map_pow,h.1 ⟨x,hx⟩ ((Obj.map_eq_zero _ _).not.mpr nx),
    h.2 ⟨y,hy⟩ ((Obj.map_eq_zero _ _).not.mpr ny),← mul_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) le

def pick_rule (m n : Menu K J) (rule : issued (Menu.map f m, Menu.map f n)) :
    Plan fun p => ∀ {t}, 0 < t → bound f p n m (-t) → False := by
  refine (pair _ rule).thenDo fun p h t ht reverse => ?_
  let W := Finset.univ.filter (fun x : m => x.val ≠ 0)
  obtain ⟨x,hx,nx⟩ := m.live
  have hw : W.Nonempty := ⟨⟨x,hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nx⟩⟩
  obtain ⟨z,hz,top⟩ := W.exists_max_image (fun x => p (Obj.map f x.val)) hw
  obtain ⟨y,hy,ny,le⟩ := h _ (Menu.mem_map.mpr ⟨z.val,z.property,rfl⟩)
    ((Obj.map_eq_zero f _).not.mpr (Finset.mem_filter.mp hz).2)
  obtain ⟨v,hv,rfl⟩ := Menu.mem_map.mp hy
  obtain ⟨w,mw,nw,b⟩ := reverse v hv ((Obj.map_eq_zero f _).not.mp ny)
  exact (sub_neg.mp (b.trans_lt (neg_neg_of_pos ht))).not_ge
    ((top ⟨w,mw⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nw⟩)).trans le)
def priced (m : ℕ) (L : List (Row K J ℤ)) (p : Table K) (t : ℝ) :=
  ∀ u ∈ L, ∃ a, bound f p u.1 u.2.1 a ∧ (m:ℝ)*a ≤ (u.2.2:ℝ)*t

def pick_build (A : Menu K J) (m N : ℕ) (L : List (Row K J ℤ))
    (hn : ∀ u ∈ L, u.2.2 ≤ (N:ℤ)) :
    Plan fun p => ∀ {t}, bound f p A 1 t → priced f m L p t →
      bound f p (build A m N L).2 (build A m N L).1 (N*t) := by
  induction L with
  | nil =>
    refine (times f A 1 N).thenDo fun p h t a _ => ?_
    simpa [build] using h a
  | cons u l ih =>
    rw [List.forall_mem_cons] at hn
    let P := build A m N l
    let k := ((N:ℤ)-u.2.2).toNat
    have hk : (k:ℝ) = N - (u.2.2:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hn.1)
    refine ((ih hn.2).both ((times f u.1 u.2.1 m).both ((times f A 1 k).both
      ((add f P.2 P.1 (u.2.1^m) (u.2.1^m)).both
      ((add f P.1 P.1 (u.1^m) (u.2.1^m)).both
      (add f (P.1*u.1^m) (P.1*u.2.1^m) (A^k) (1^k))))))).thenDo
      fun p h t a ok => ?_
    obtain ⟨tail,pow,ak,keep,row,last⟩ := h
    rw [priced,List.forall_mem_cons] at ok
    obtain ⟨b,hb,limit⟩ := ok.1
    have old := keep (tail a ok.2) (same f p _)
    have new := last (row (same f p _) (pow hb)) (ak a)
    rw [add_zero] at old
    rw [one_pow,mul_one,zero_add,hk,sub_mul] at new
    rintro x (hx|hx) nx
    · exact old x hx nx
    obtain ⟨y,hy,ny,r⟩ := new x hx nx
    exact ⟨y,hy,ny,by linarith only [limit,r]⟩

def pick_gap [Fintype J] (A Z : Menu K J) (j s m h : ℕ) (L : List (Row K J ℤ)) :
    Plan fun p => ∀ {t}, bound f p A 1 t → bound f p 1 A (-t) → priced f m L p t →
      let out := outputs A j s m h L
      bound f p (out.2.2*Z) (out.1*Z) (-t) := by
  let P := build A m (pad L) L
  let X := P.1 * A^(pad L)
  let d := 2 * copies (j+4) s m (Fintype.card J) h L
  refine ((pick_build f A m _ L (TensorHeight.Panel.cover L)).both
    ((times f 1 A (pad L)).both ((add f P.2 P.1 (1^(pad L)) (A^(pad L))).both
    ((repeated f P.2 X d).both ((add f (A^j) (A^j) 1 A).both
    ((add f (A^j) (A^(j+1)) (repeatRows P.2 d) (X^d)).both
      (add f (A^j*repeatRows P.2 d) (A^(j+1)*X^d) Z Z))))))).thenDo fun p w t a b good => ?_
  obtain ⟨cap,pow,shift,reps,step,join,final⟩ := w
  have same_cost : bound f p P.2 X 0 := by
    simpa [mul_neg,P,X] using shift (cap a good) (pow b)
  have extra : bound f p (A^j) (A^(j+1)) (-t) := by
    simpa [pow_succ] using step (same f p _) b
  have law := final (join extra (reps same_cost)) (same f p Z)
  rw [add_zero,add_zero] at law
  exact law

lemma note_cost (p : Table K) (x : Obj K J) :
    (∀ y ∈ note x, p (Obj.map f y) = p (Obj.map f x)) := by
  unfold note
  split
  · next h => simp [h,p.one,p.zero]
  · simp

lemma note_one (p : Table K) (x : Obj K J) (a : ℝ) :
    bound f p (note x) 1 a ↔ p (Obj.map f x) ≤ a := by
  unfold bound
  simp only [Menu.mem_one,exists_eq_left,ne_eq,not_false_eq_true,one_ne_zero,
    true_and,map_one,p.one,sub_zero]
  obtain ⟨y,hy,ny⟩ := (note x).live
  exact ⟨fun h => by simpa [note_cost f p x y hy] using h y hy ny,
    fun h z hz _ => by rwa [note_cost f p x z hz]⟩

lemma one_note (p : Table K) (x : Obj K J) (a : ℝ) :
    bound f p 1 (note x) a ↔ -p (Obj.map f x) ≤ a := by
  unfold bound
  simp only [Menu.mem_one,forall_eq,ne_eq,one_ne_zero,not_false_eq_true,true_implies,map_one,
    p.one,zero_sub]
  obtain ⟨y,hy,ny⟩ := (note x).live
  exact ⟨fun ⟨z,hz,_,e⟩ => by rwa [note_cost f p x z hz] at e,
    fun h => ⟨y,hy,ny,by rwa [note_cost f p x y hy]⟩⟩

def window (a : Cube.Checked.Outline K) (g : a.B → Plane) (j : ℕ)
    (rule : issued (Menu.map g (TensorHeight.Checked.sheet a j).1,Menu.map g (TensorHeight.Checked.sheet a j).2))
    {t : ℝ} (ht : 0 < t)
    (metric : ∀ i l, dist (g i) (g l) = t * dist (a.b i) (a.b l)) :
    Plan fun p : Table K => (∀ i l, p (Raw.edge K (g i) (g l) (Fin 2)).obj = dist (g i) (g l)) →
      (∀ u ∈ a.window.caps, p (Obj.map g u.1) ≤ t*u.2) → False := by
  let A := Certified.anchor a
  let row := pick_rule g _ _ rule
  refine (row.both (pick_gap g A (Menu.single a.pins a.live) j a.C a.window.scale
    a.window.pairs.length (signed a))).thenDo fun p hh wire caps => ?_
  obtain ⟨le,gap⟩ := hh
  have edge (i l) : p (Obj.map g (Raw.edge K i l (Fin 2)).obj) =
      t*dist (a.b i) (a.b l) := by
    rw [←Raw.map_obj,Raw.map_edge,wire i l,metric]
  have base := edge a.start a.stop
  rw [a.unit,mul_one] at base
  have up : bound g p A 1 t := by
    simpa [note,Raw.edge_ne,A,Certified.anchor] using (note_one g p _ _).mpr base.le
  have down : bound g p 1 A (-t) := by
    simpa [note,Raw.edge_ne,A,Certified.anchor] using (one_note g p _ _).mpr (neg_le_neg base.ge)
  have rows : ∀ u ∈ comparisons a, bound g p u.1 u.2.1 (t*u.2.2) := by
    simp only [comparisons,TensorHeight.Panel.rows,List.forall_mem_append,List.forall_mem_map,
      note_one,one_note]
    refine ⟨⟨fun i _ => (edge i.1 i.2).le,?_⟩,caps⟩
    intro i _
    rw [mul_neg,edge]
  apply le ht (gap up down ?_)
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  refine ⟨_,rows u hu,?_⟩
  rw [←mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (Int.le_ceil _) ht.le

end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows
end
