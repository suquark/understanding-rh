module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.Loop

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Cube OneTarget
open TensorHeight.Checked
namespace Certified.Ticket
variable {K I : Type} [Field K] [Fintype I]
open GridApprox (Site)
def extentQ (u : I → Site) : ℚ :=
  ∑ i, ∑ k, |u i k|

lemma extent_le (u : I → Site) : extent (Survey.site ∘ u) ≤ (extentQ u:ℝ) := by
  unfold extent extentQ
  push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  have eq : ‖Survey.site (u i)‖ ^ 2 = (u i 0:ℝ)^2 + (u i 1:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    rfl
  rw [Function.comp_apply,Fin.sum_univ_two]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [eq,sq_abs (u i 0:ℝ),sq_abs (u i 1:ℝ),
    mul_nonneg (abs_nonneg (u i 0:ℝ)) (abs_nonneg (u i 1:ℝ))]

/-- A rational upper bound for the total displacement and distance errors. -/
def bill (k : ℕ) (x : ℚ) := (k:ℚ)*(3*x+4) + (k:ℚ)*((k:ℚ)*(9*x+12))

theorem bill_le (v : I → Plane) (x : ℚ) (h : extent v ≤ (x:ℝ)) :
    Frame.billBound v Finset.univ 1 ≤ (bill (Fintype.card I) x:ℝ) := by
  have xp := (extent_nonneg v).trans h
  have h0 := extent_nonneg v
  have loss : Frame.lossBound v 1 ≤ 3*(x:ℝ)+4 := by
    unfold Frame.lossBound
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    refine le_trans (b:=1*(20*(x:ℝ)+10*1+4*(x:ℝ)^2)) ?_ ?_
    · gcongr
    · nlinarith [sq_nonneg (x:ℝ)]
  have pair : Frame.pairBound v 1 ≤ 9*(x:ℝ)+12 := by
    unfold Frame.pairBound
    linear_combination 3*loss
  unfold Frame.billBound bill
  push_cast
  refine add_le_add ?_ ?_
  · simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ (α := I)) (fun _ _ => loss)
  · simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ (α := I)) (fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ (α := I)) (fun _ _ => pair))

end Certified.Ticket
end

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Cube OneTarget
open TensorHeight.Checked
namespace Certified.Ticket
variable {K I : Type} [Field K] [Fintype I]
open GridApprox (Site)

def widthBits (n : ℕ) := Nat.log 2 n + 1

lemma bits_bound (X : Type) [Finite X] : bits X ≤ widthBits (Nat.card X) := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  let _ := Fintype.ofFinite X
  rw [bits_le_iff,Real.rpow_natCast,Nat.card_eq_fintype_card,widthBits]
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card X)).le

def bound (u : I → Site) (j c N : ℕ) (η : ℚ) :=
  let x := extentQ u
  let f := 2*((c:ℚ) * (x+1) + j) + 2 + 4*x
  let A := max (N:ℚ) ((j:ℚ) / η)
  max f (max (16*f*(bill (Fintype.card I) x * A)^2) (4*(Fintype.card I:ℚ)*j))

def level (u : I → Site) (j c N : ℕ) (η : ℚ) := ⌊bound u j c N η⌋₊ + 1


end Certified.Ticket
end

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open TensorHeight.Checked Cube OneTarget
open scoped Classical

namespace Certified
open FiniteInput
namespace Query
open Ticket
variable {K I S X : Type} [Field K] [Fintype I] [NumberField K] [Rows K]
  [Finite S] [Fintype X] (a : Query K I S X)

def width (X : Type) [Fintype X] := widthBits (Fintype.card X)

def stage := level a.m.u a.j (2 ^ Fintype.card I) (width X) a.m.δ

lemma cutoff_lt : a.shape.cutoff (a.shape.multiplier (width X)) < (a.stage:ℝ) := by
  let c := 2 ^ Fintype.card I
  let N := width X
  let u := a.m.u
  let η := a.m.δ
  have lim : (bound u a.j c N η:ℝ) < (level u a.j c N η:ℝ) := by
    unfold level
    exact_mod_cast Nat.lt_floor_add_one (bound u a.j c N η)
  refine lt_of_le_of_lt ?_ lim
  have ex : extent a.v ≤ (extentQ u:ℝ) := extent_le u
  have ex0 := extent_nonneg a.v
  have pos := a.pos
  have C : (Fintype.card (Corner I):ℝ) ≤ c := by
    unfold Corner BP box c
    rw [Fintype.card_coe,card_grid]
  let f := 2*((Fintype.card (Corner I):ℝ) * (extent a.v+1) + a.j) + 2 + 4*extent a.v
  have fv : f ≤ 2*((c:ℝ) * ((extentQ u:ℝ)+1) + a.j) + 2 + 4*(extentQ u:ℝ) := by
    unfold f
    gcongr
  have f0 : 0 ≤ f := by unfold f; positivity
  have bg : 0 ≤ Frame.billBound a.v Finset.univ 1 := by
    exact le_trans (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Frame.loss_part a.v Finset.univ 1 zero_le_one)
  have bt := bill_le a.v _ ex
  have divpos : 0 ≤ (a.j:ℝ)/a.η := by positivity
  have pp : 0 ≤ max (N:ℝ) ((a.j:ℝ)/a.η) :=
    divpos.trans (le_max_right ..)
  unfold Cube.Checked.HeldCase.cutoff Cube.Checked.HeldCase.factor Cube.Checked.HeldCase.allowance Cube.Checked.HeldCase.multiplier bound
  simp only [Query.shape]
  push_cast
  exact max_le_max fv (max_le_max
    (mul_le_mul (mul_le_mul_of_nonneg_left fv (by norm_num)) (pow_le_pow_left₀
      (mul_nonneg bg pp)
      (mul_le_mul bt le_rfl pp (bg.trans bt)) 2)
      (sq_nonneg _) (mul_nonneg (by norm_num) (f0.trans fv))) le_rfl)

/-- Every requested coefficient table has exactly the original format. -/
lemma represented (W : Obj K I) (hw : W ∈ a.shape.L) :
    ∃ R : Raw K I, R.obj = W ∧ bits R.X ≤ width X := by
  have entry (v : X → K) :
      ∃ R : Raw K I, R.obj = Obj.map a.k (Raw.of a.L v).obj ∧ bits R.X ≤ width X := by
    refine ⟨(Raw.of a.L v).map a.k,Raw.map_obj ..,?_⟩
    change bits X ≤ widthBits (Fintype.card X)
    rw [← Nat.card_eq_fintype_card]
    exact bits_bound X
  change W ∈ insert a.T (a.shape.Q.image Prod.fst) at hw
  rw [a.real_fees] at hw
  rcases Finset.mem_insert.mp hw with rfl|mem
  · exact entry a.z
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  rcases Finset.mem_insert.mp hx with rfl|h
  · exact entry a.z
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact entry (a.z - errors a.z a.e i)

open Panel in
def compileRows :=
  let r := nextBatch a.stage
  let A := Menu.single (Raw.edge K (Cube.anchor r (0 : I → ℕ)) (Sum.inr none) (Fin 2)).obj
    (Raw.edge_ne _ _ _ _)
  let Z := Menu.single (pinTable K I r) (a.shape.outline r).live
  let m := 2 * (r.n^3 * (Fintype.card I + 1))
  let rows := IntPanel.list r a.m.u m Finset.univ.toList Finset.univ.toList a.shape.charges
  let out := outputs A a.j (budget I r) m (a.shape.outline r).window.pairs.length rows
  (out.1 * Z,out.2.1,out.2.2 * Z)

open Panel in
theorem compileRows_eq :
    a.compileRows = sheetRows (a.shape.outline (nextBatch a.stage)) a.j := by
  let r := nextBatch a.stage
  let w := a.shape.outline r
  have eq := IntPanel.list_eq r a.m.u w.window.scale a.shape rfl
  let A := Menu.single (Raw.edge K w.start w.stop (Fin 2)).obj (Raw.edge_ne _ _ _ _)
  let Z := Menu.single w.pins w.live
  exact congrArg (fun L =>
    let p := outputs A a.j w.C w.window.scale w.window.pairs.length L
    (p.1 * Z,p.2.1,p.2.2 * Z)) eq

end Query

end Certified
end
