module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Diagonal.Walk
public import RH.Tensor.Separation.SeparatorTree
public import RH.Tensor.Planar.DiskBasic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
# Closed flow and Euler count

At each vertex take the port sum. Add a scalar to the root sum, and
record both ends' sum once per pair, stubs included. The map is onto and
its kernel consists of closed flows. Face differences and one base value
give the Euler criterion for the closed area identity.
-/
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

section Prefix

variable {n : ℕ}

theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  obtain _|n := n
  · exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc) i

def partialSums (x : Fin n → ℚ) : Fin n → ℚ :=
  match n, x with
  | 0, _ => Fin.elim0
  | _+1, x => Fin.induction 0 fun i t => t + x i.castSucc

theorem diff [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∀ i, partialSums x (i+1) - partialSums x i = x i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  let c := partialSums x
  have aux (i : Fin n) : c (i.castSucc + 1) - c i.castSucc = x i.castSucc := by
    simp [c, partialSums, Fin.coeSucc_eq_succ]
  refine Fin.lastCases ?_ aux
  have : ∑ i, (c (i+1) - c i) = ∑ i, x i := by
    rw [Finset.sum_sub_distrib, h]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) c)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc x] at this
  simp only [aux] at this
  exact add_left_cancel this

private theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    linear_combination ht - 2 * (∑ i, y (Fin.succ i)) * hs

theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  have := area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)
  simpa [hy] using this

end Prefix

variable {V : Type}

def rot : Equiv.Perm (Dart V) :=
  (Equiv.refl V).prodCongr (Equiv.addRight 1)

theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl

def face (G : Map V) : Equiv.Perm (Dart V) :=
  G.involutive.toPerm.trans rot

theorem face_apply (G : Map V) (d : Dart V) :
    face G d = rot (G.flip d) := rfl

namespace Net
def deriv (c : Dart V → ℚ) (d : Dart V) : ℚ := c (rot d) - c d

variable [Fintype V]
theorem totalFormula {G : Map V} {l : List (Dart V)} (x y c : Dart V → ℚ) (hc : deriv c = x)
    (hy : G.Flow l y) :
    totalArea (fun d => (x d,y d)) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this

end Net

/-- One representative per edge, including each fixed point. -/
abbrev Position (k : Dart V → ℕ) (G : Map V) := {d // k d ≤ k (G.flip d)}

def cardForm (G : Map V) (k : Dart V → ℕ) (r : V) :
    ((Dart V → ℚ) × ℚ) →ₗ[ℚ] ((V → ℚ) × (Position k G → ℚ)) where
  toFun z := (fun v => (∑ p, z.1 (v,p)) + if v = r then z.2 else 0,
              fun i => z.1 i.val + z.1 (G.flip i.val))
  map_add' := by intros; ext <;> simp [Finset.sum_add_distrib] <;> (try split_ifs) <;> ring
  map_smul' := by intros; ext <;> simp [Finset.mul_sum,mul_add]

def unit (v : V) : V → ℚ := fun a => if a = v then 1 else 0

private theorem unitSum (d : Dart V) (v : V) : ∑ p, unit d (v,p) = unit d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [unit,h]

private theorem unitDot [Fintype V] (a : V) (w : V → ℚ) :
    ∑ i, w i * unit a i = w a := by simp [unit]

variable (G : Map V) (k : Dart V → ℕ) (r : V)
local notation "T" => cardForm G k r

private theorem bridge (d : Dart V) :
    T (unit d - unit (G.flip d),0) = (unit d.1 - unit (G.flip d).1,0) := by
  ext x
  · simp [cardForm,Finset.sum_sub_distrib,unitSum]
  · simp [cardForm,unit,G.involutive.injective.eq_iff,
      show G.flip x.val = d ↔ x.val = G.flip d from G.involutive.eq_iff]
    split_ifs <;> ring

/-- Send one unit to the root. The extra coordinate absorbs it there. -/
private theorem sends (conn : G.Preconn) (v : V) :
    ∃ x, T x = (unit v,0) := by
  refine (conn r v).induct (P := fun v => ∃ x, T x = (unit v,0)) ?_ ?_
  · exact ⟨(0,1),by ext <;> simp [cardForm,unit]⟩
  · intro v p ih
    obtain ⟨x,hx⟩ := ih
    refine ⟨x - (unit (v,p) - unit (G.flip (v,p)), 0), ?_⟩
    rw [map_sub,hx,bridge]
    exact Prod.ext (sub_sub_cancel ..) (sub_zero _)

variable [Fintype V] (hi : Injective k) (conn : G.Preconn)
include hi conn

theorem cardForm_surj : Surjective T := by
  rintro ⟨a,b⟩
  choose w hw using sends G k r conn
  let f (d : Dart V) := if h : k d ≤ k (G.flip d) then b ⟨d,h⟩/2 else
      b ⟨G.flip d,by rw [G.flip_flip]; exact le_of_not_ge h⟩/2
  have same (d) : f (G.flip d) = f d := by
    unfold f
    split_ifs with p q t
    · rw [G.flip_flip] at p
      congr 2
      exact Subtype.ext (hi (le_antisymm p q))
    · rfl
    · congr 2
      exact Subtype.ext (G.flip_flip _)
    · rw [G.flip_flip] at p
      omega
  let m := T (f,0)
  refine ⟨(f,0) + ∑ v, (a v - m.1 v) • w v, ?_⟩
  rw [map_add,map_sum]
  simp_rw [map_smul,hw]
  ext d
  · simp [m,Prod.fst_sum,Finset.sum_apply,unit]
  · simp [Prod.snd_sum,cardForm,same]
    simp [f,d.property]

omit hi conn in
theorem ker_iff (x : (Dart V → ℚ) × ℚ) :
    x ∈ LinearMap.ker T ↔ G.Flow [] x.1 ∧ x.2 = 0 := by
  rw [LinearMap.mem_ker, Prod.ext_iff]
  change ((fun v => (∑ p, x.1 (v,p)) + if v = r then x.2 else 0) = 0 ∧
      (fun i : Position k G => x.1 i.val + x.1 (G.flip i.val)) = 0) ↔ _
  constructor
  · rintro ⟨v,e⟩
    have neg (d : Dart V) (_ : d ∉ ([] : List (Dart V))) : x.1 (G.flip d) = -x.1 d := by
      rcases le_total (k d) (k (G.flip d)) with h|h
      · exact eq_neg_of_add_eq_zero_right (congrFun e ⟨d,h⟩)
      · have z := congrFun e ⟨G.flip d,by simpa⟩
        simpa using eq_neg_of_add_eq_zero_left z
    have z : x.2 = 0 := by
      have hz : ∑ w, ∑ p, x.1 (w,p) = 0 :=
        (sum_boundary_eq (by simp : ([] : List (Dart V)).Nodup) (by simp) neg).symm
      have := congrArg (fun f : V → ℚ => ∑ w, f w) v
      simpa [Finset.sum_add_distrib,hz] using this
    exact ⟨⟨fun i => by simpa [z] using congrFun v i,neg⟩, z⟩
  · rintro ⟨h,z⟩
    exact ⟨funext fun v => by simp [z,h.sum],funext fun i => by simp [h.neg]⟩

omit hi conn
open Net

def nextFace (G : Map V) (d : Dart V) : List (Dart V) := [face G d]

def leader (G : Map V) (k : Dart V → ℕ) (d : Dart V) :=
  (Walk.run k (nextFace G) (Nat.card (Dart V)) d).1

omit [Fintype V] in
theorem lead_read {α : Type} (u : Dart V → α) (h : ∀ d, u (face G d) = u d) (d) :
    u (leader G k d) = u d := by
  suffices ∀ m d, u (Walk.run k (nextFace G) m d).1 = u d by exact this _ d
  intro m
  induction m with
  | zero => intro d; rfl
  | succ m ih =>
    intro d
    rcases Walk.came k (nextFace G) m d with e|⟨y,hy,e⟩
    · rw [e]
    obtain rfl : y = face G d := List.mem_singleton.mp hy
    rw [e]
    exact (ih _).trans (h d)

include hi in
theorem lead_next (d) : leader G k (face G d) = leader G k d := by
  have le (d) : k (leader G k d) ≤ k (leader G k (face G d)) :=
    ((Walk.correct k (nextFace G) (le_refl _) d).adj _
      (List.mem_map_of_mem (show face G d ∈ nextFace G d by simp [nextFace]))).1
  exact hi ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun x _ => le x)).mp
    (Equiv.sum_comp (face G) (k ∘ leader G k)).symm d (Finset.mem_univ _)).symm

abbrev Head (G : Map V) (k : Dart V → ℕ) := {d // leader G k d = d}

def readFace (hi : Injective k) (a : Head G k → ℚ) (d : Dart V) : ℚ :=
  a ⟨leader G k d, lead_read G k (leader G k) (lead_next G k hi) d⟩

include hi

theorem compatible (a : Head G k → ℚ) (d : Dart V) :
    readFace G k hi a (face G d) = readFace G k hi a d :=
  congrArg a (Subtype.ext (lead_next G k hi d))

theorem faceflow (a : Head G k → ℚ) :
    G.Flow [] (deriv (readFace G k hi a)) := by
  have cross (d) : readFace G k hi a (rot d) = readFace G k hi a (G.flip d) := by
    simpa [face_apply] using compatible G k hi a (G.flip d)
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => readFace G k hi a (v,p))
  · intro d _
    simp [deriv,cross,sub_eq_add_neg,add_comm]

def potential (hi : Injective k) : (Head G k → ℚ) →ₗ[ℚ] (LinearMap.ker T × ℚ) where
  toFun a := (⟨(deriv (readFace G k hi a),0), (ker_iff ..).mpr ⟨faceflow ..,rfl⟩⟩,
              readFace G k hi a (r,0))
  map_add' := by intros; ext <;> simp [readFace,deriv]; ring
  map_smul' := by intros; ext <;> simp [readFace,deriv,mul_sub]

include conn

theorem pot_inj : Injective (potential G k r hi) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  let c := readFace G k hi a
  have e : deriv c = 0 := congrArg (fun x => x.1.val.1) h
  have fix (d) : c (rot d) = c d := by simpa [deriv,c,sub_eq_zero] using congrFun e d
  have base (v : V) : ∀ p, c (v,p) = c (v,0) :=
    cycle_induction rfl (fun i ih => (fix (v,i)).trans ih)
  funext i
  have j : c i.val = a i := congrArg a (Subtype.ext i.property)
  rw [← j,show (0:Head G k → ℚ) i = c (r,0) from (congrArg Prod.snd h).symm,
    show c i.val = c (i.val.1,0) from base _ _]
  refine (conn _ _).const (fun v => c (v,0)) ?_
  intro u
  have z : c (rot (G.flip u)) = c u := compatible G k hi a u
  exact (base _ _).symm.trans (z.symm.trans ((fix _).trans (base _ _)))

omit hi in
include k in
/-- Subtract the contribution of the unit routes at the two ends of
each edge. The resulting closed test makes the potentials agree. -/
private theorem recover (disk : G.Disk []) (x : Dart V → ℚ)
    (hx : G.Flow [] x) (t : ℚ) :
    ∃ c, (∀ d, c (face G d) = c d) ∧ deriv c = x ∧ c (r,0) = t := by
  let c (d : Dart V) := partialSums (fun i => x (d.1,i)) d.2
  have hc (d) : c (rot d) - c d = x d := diff _ (hx.sum d.1) d.2
  let a (d) := 2*c d + x d
  choose w hw using sends G k r conn
  let s (v) := ∑ i, a i * (w v).1 i
  have edge (d : Dart V) : a d - a (G.flip d) = s d.1 - s (G.flip d).1 := by
    let u := (unit d - unit (G.flip d), (0:ℚ)) - (w d.1 - w (G.flip d).1)
    have mem : u ∈ LinearMap.ker T := by
      unfold u
      rw [LinearMap.mem_ker,map_sub,map_sub,hw,hw,bridge]
      exact Prod.ext (sub_self _) (by simp)
    have hy := ((ker_iff G k r u).mp mem).1
    have z : ∑ i, a i * u.1 i = 0 :=
      (totalFormula _ _ _ (funext hc) hy).symm.trans (disk _ (hx.pair hy))
    simp only [u,Prod.fst_sub,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
      unitDot,sub_eq_zero] at z
    exact z
  let q d := c d - s d.1/2
  refine ⟨fun d => q d + (t-q (r,0)),?_,?_,by ring⟩
  · intro d
    have e := edge d
    dsimp [q,face_apply,rot_apply,a] at *
    linear_combination hc (G.flip d) - e / 2 + hx.neg d (by simp) / 2
  · funext d
    simpa [deriv,q,rot_apply] using hc d

omit conn in
private theorem integral (a : Head G k → ℚ) (y : Dart V → ℚ) (hy : G.Flow [] y) :
    totalArea (fun d => (deriv (readFace G k hi a) d,y d)) = 0 := by
  let c := readFace G k hi a
  let f d := (2*c d + deriv c d)*y d
  have hn (d) : f (G.flip d) = -f d := by
    have e : c (rot (G.flip d)) = c d := compatible G k hi a d
    have p : c (rot d) = c (G.flip d) := by simpa [face_apply] using compatible G k hi a (G.flip d)
    simp only [f, hy.neg d (by simp), deriv, e, p]
    ring
  rw [totalFormula _ _ _ rfl hy]
  rw [Fintype.sum_prod_type]
  exact (sum_boundary_eq (G:=G) (b:=[]) (by simp) (by simp) (fun d _ => hn d)).symm

include r in
/-- For the closed identity, count one leader per face and one
representative per orbit of the flip. This includes all fixed ports. -/
theorem criterion :
    G.Disk [] ↔ Nat.card (Head G k) + Nat.card V + Nat.card (Position k G) = Nat.card (Dart V) + 2 := by
  let D := potential G k r hi
  have hv : Surjective D ↔ Nat.card (Head G k) = finrank ℚ (LinearMap.ker T) + 1 := by
    simp only [Nat.card_eq_fintype_card, ← finrank_pi (R := ℚ),← finrank_self ℚ,← finrank_prod]
    have h := pot_inj G k r hi conn
    exact ⟨fun e => (LinearEquiv.ofBijective D ⟨h,e⟩).finrank_eq,
      fun e => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp h⟩
  have dim := (T).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (cardForm_surj G k r hi conn),finrank_top] at dim
  simp only [finrank_prod,finrank_pi,finrank_self,← Nat.card_eq_fintype_card] at dim
  rw [show Nat.card (Head G k) + Nat.card V + Nat.card (Position k G) = Nat.card (Dart V) + 2 ↔
      Surjective D by rw [hv]; omega]
  constructor
  · rintro disk ⟨x,t⟩
    obtain ⟨hx,hz⟩ := (ker_iff G k r x.val).mp x.property
    obtain ⟨c,hc,e,g⟩ := recover G k r conn disk x.val.1 hx t
    let a (i : Head G k) := c i.val
    have ha : readFace G k hi a = c := funext (lead_read G k c hc)
    refine ⟨a,Prod.ext (Subtype.ext (Prod.ext ?_ hz.symm)) ?_⟩
    · change deriv (readFace G k hi a) = _
      rwa [ha]
    · change readFace G k hi a (r,0) = _
      rwa [ha]
  · intro onto u hu
    have hx : G.Flow [] (fun d => (u d).1) :=
      ⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg Prod.fst (hu.neg d hd)⟩
    have hy : G.Flow [] (fun d => (u d).2) :=
      ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd => congrArg Prod.snd (hu.neg d hd)⟩
    obtain ⟨a,h⟩ := onto (⟨(_,0),(ker_iff ..).mpr ⟨hx,rfl⟩⟩,0)
    have e : deriv (readFace G k hi a) = fun d => (u d).1 := congrArg (fun x => x.1.val.1) h
    have z := integral G k hi a _ hy
    rw [e] at z
    exact z

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
