module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Probes.Depth
public import Mathlib.Algebra.MvPolynomial.Eval
public import RH.Geometry.Reflection.Probes.Forced
import RH.Bounds.PrimePowers.Sensors.Holds

/-! # Probe depth by finite derivations

A request costs one unit of error. Splitting passes on just its own cost.
A split variable can be reused in several derivations with different costs.
Each finite evaluation takes the least of the costs actually requested.
-/

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
noncomputable section

structure Fork (q : ℕ) (E : Type) where
  x : E → ZMod q
  f : Plane → ℝ
  l : PL
  r : PL
  disj : ∀ P, min (l P) (r P) ≤ 0

abbrev Form (q : ℕ) (E : Type) := MvPolynomial (Fork q E) (E → ZMod q)

open MvPolynomial (C X)
variable {q : ℕ} {E : Type} {T : View Plane E} {B : Batch q E}

/-- In Rule T B n u f, loss of input precision ε costs at most nε plus any
positive tolerance. The last two rules apply only to genuine signals. -/
inductive Rule (T : View Plane E) (B : Batch q E) : ℕ → Form q E → (Plane → ℝ) → Prop
  | request {x f} : (x, f) ∈ B → Rule T B 1 (C x) f
  | holds {x V} : T.center.Holds V x → Rule T B 0 (C x) (fun P => ⟪V, P⟫)
  | zero (f) : Rule T B 0 0 f
  | base (x) : Rule T B 0 (C x) 0
  | indet (s : Fork q E) : Rule T B 0 (X s) 0
  | mono {u f g n} : Rule T B n u f → (∀ P, g P ≤ f P) → Rule T B n u g
  | sup {u f g n m} : Rule T B n u f → Rule T B m u g →
      Rule T B (max n m) u (fun P => max (f P) (g P))
  | add {u v f g n m} : Rule T B n u f → Rule T B m v g →
      Rule T B (max n m) (u+v) (fun P => min (f P) (g P))
  | smul {u f n} : Rule T B n u f → ∀ c : ZMod q, Rule T B n (c • u) f
  | mul {u v f g h n m} : Rule T B n u f → Rule T B m v g →
      (∀ P Q, h (P+Q) ≤ f P + g Q) → Rule T B (n+m) (u*v) h
  | pow {u f n} : Rule T B n u f → ∀ i : ℕ,
      Rule T B (q^i*n) (u^(q^i)) (fun P => (q : ℝ)^i * f (((q : ℝ)^i)⁻¹ • P))
  | left (s : Fork q E) {n} : Rule T B n (C s.x) s.f →
      Rule T B n (X s) (fun P => s.f P + s.l P)
  | right (s : Fork q E) {n} : Rule T B n (C s.x) s.f →
      Rule T B n (C s.x - X s) (fun P => s.f P + s.r P)

theorem Rule.bottom (T : View Plane E) (B : Batch q E) (u : Form q E) :
    Rule T B 0 u 0 := by
  induction u using MvPolynomial.induction_on with
  | C x => exact .base x
  | add _ _ a b => simpa only [min_self, max_self] using Rule.add a b
  | mul_X p s a => exact Rule.mul a (.indet s) (by simp)

def paperDepth [Fact q.Prime] [Nonempty E] (T : View Plane E) (B : Batch q E) : Depth q E :=
  { A := Form q E
    ι := IsScalarTower.toAlgHom _ _ _
    Has := fun p f => ∃ n, Rule T B n p f
    zero f := ⟨_, .zero f⟩
    bottom u := ⟨_, Rule.bottom T B u⟩
    mono h b := h.elim fun _ a => ⟨_, .mono a b⟩
    sup h g := h.elim fun _ a => g.elim fun _ b => ⟨_, .sup a b⟩
    add h g := h.elim fun _ a => g.elim fun _ b => ⟨_, .add a b⟩
    smul h c := h.elim fun _ a => ⟨_, .smul a c⟩
    mul h g b := h.elim fun _ a => g.elim fun _ c => ⟨_, .mul a c b⟩
    pow h i := h.elim fun _ a => ⟨_, .pow a i⟩
    split := fun {x f} h l r hd =>
      let s : Fork q E := ⟨x, f, l, r, hd⟩
      ⟨X s, h.elim fun n a => ⟨⟨n, .left s a⟩, ⟨n, .right s a⟩⟩⟩ }

namespace Replay

abbrev Pending (q : ℕ) (E : Type) := List (Fork q E × ℕ)
def lower (ε : ℝ) (n : ℕ) (f : Plane → ℝ) (P : Plane) := f P - n * ε

variable {I J : Type} {ε δ η : ℝ} {L : Pending q E}
  {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}

/-- An instruction for a genuine signal, at a fixed input error. -/
def Deliver (T : View Plane E) (B : Batch q E) (ε : ℝ) (x : E → ZMod q)
    (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, ∀ {I : Type} (W : Bose (ZMod q) E I), Based T B W ε →
    ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
      Future W V e ∧ Reach V (Signal.C x) f δ

def Ok (T : View Plane E) (B : Batch q E) (ε : ℝ) (L : Pending q E) : Prop :=
  ∀ s n, (s,n) ∈ L → Deliver T B ε s.x (lower ε n s.f)

def Filled (W : Bose (ZMod q) E I) (ε δ : ℝ) (s : Fork q E) (n : ℕ)
    (y : Signal (ZMod q) E I) : Prop :=
  Reach W y (fun P => lower ε n s.f P + s.l P) δ ∧
  Reach W (Signal.C s.x - y) (fun P => lower ε n s.f P + s.r P) δ

theorem Filled.rename {s : Fork q E} {n y} (h : Filled W ε δ s n y)
    {e : I → J} (he : Future W V e) : Filled V ε δ s n (Signal.rename e y) := by
  refine ⟨h.1.rename he.embeds, ?_⟩
  simpa only [map_sub, Signal.rename_C] using h.2.rename he.embeds

theorem Ok.fill (ok : Ok T B ε L) (hδ : 0 < δ) (hW : Based T B W ε) :
    ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
      Future W V e ∧ ∀ s n, (s,n) ∈ L → ∃ y, Filled V ε δ s n y := by
  induction L generalizing I with
  | nil => exact ⟨_,W,_,.refl _,by simp⟩
  | cons z L ih =>
    obtain ⟨s,n⟩ := z
    obtain ⟨_,V,e,he,hr⟩ := ok s n (by simp) _ (half_pos hδ) W hW
    obtain ⟨_,U,d,hd,y,hy,hz⟩ := hr.split (half_lt_self hδ) s.l s.r s.disj
    rw [Signal.rename_C] at hz
    have h : Filled U ε δ s n y := ⟨hy,hz⟩
    obtain ⟨_,Z,g,hg,H⟩ := ih (fun t k ht => ok t k (List.mem_cons_of_mem _ ht))
      (hW.future (he.trans hd))
    refine ⟨_,Z,_,(he.trans hd).trans hg,fun t k ht => ?_⟩
    rcases List.mem_cons.mp ht with h' | h'
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
      exact ⟨_,h.rename hg⟩
    · exact H t k h'

abbrev Eval (q : ℕ) (E I : Type) := Form q E →ₐ[ZMod q] Signal (ZMod q) E I
structure Ready (W : Bose (ZMod q) E I) (ε δ : ℝ) (L : Pending q E) (φ : Eval q E I) : Prop where
  constant (x) : φ (C x) = Signal.C x
  basic (s) : Reach W (φ (X s)) 0 δ
  filled (s n) : (s,n) ∈ L → Filled W ε δ s n (φ (X s))

theorem Ready.future {φ : Eval q E I} (h : Ready W ε δ L φ)
    {e : I → J} (he : Future W V e) : Ready V ε δ L ((Signal.rename e).comp φ) :=
  ⟨fun x => by rw [AlgHom.comp_apply, h.constant, Signal.rename_C],
    fun s => (h.basic s).rename he.embeds, fun s n a => (h.filled s n a).rename he⟩

/-- Fill one variable for each fork, using its least requested cost in L.
Variables outside L may be set to zero. -/
theorem prepare (he : 0 ≤ ε) (h : ∀ s n, (s,n) ∈ L → ∃ y, Filled W ε δ s n y) :
    ∃ φ, Ready W ε δ L φ := by
  classical
  have one (s : Fork q E) : ∃ y, Reach W y 0 δ ∧ ∀ n, (s,n) ∈ L → Filled W ε δ s n y := by
    by_cases hs : ∃ n, (s,n) ∈ L
    · obtain ⟨y,hy,hz⟩ := h s _ (Nat.find_spec hs)
      refine ⟨y, hy.lower (fun _ => le_max_right ..), fun n hn => ?_⟩
      have b (P) : lower ε n s.f P ≤ lower ε (Nat.find hs) s.f P :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.find_min' hs hn)) he) _
      exact ⟨hy.lower (fun P => (add_le_add_left (b P) _).trans (le_max_left ..)),
        hz.lower (fun P => (add_le_add_left (b P) _).trans (le_max_left ..))⟩
    · exact ⟨0, Reach.zero, fun n hn => False.elim (hs ⟨n,hn⟩)⟩
  choose y hy using one
  refine ⟨MvPolynomial.aevalTower Signal.C y, MvPolynomial.aevalTower_C _ _, ?_, ?_⟩
  · intro s
    rw [MvPolynomial.aevalTower_X]
    exact (hy s).1
  · intro s n hn
    rw [MvPolynomial.aevalTower_X]
    exact (hy s).2 n hn

/-- The positive integer a controls only the precision η of auxiliary splits.
It never multiplies the loss nε already included in the lowered target. -/
def Acts (T : View Plane E) (B : Batch q E) (ε : ℝ) (L : Pending q E)
    (u : Form q E) (f : Plane → ℝ) (a : ℕ) : Prop :=
  ∀ η > 0, ∀ {I : Type} {W : Bose (ZMod q) E I} (φ : Eval q E I),
    Based T B W ε → Ready W ε η L φ →
    ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
      Future W V e ∧ Reach V (Signal.rename e (φ u)) f (a*η)

def Plan (T : View Plane E) (B : Batch q E) (ε : ℝ) (u : Form q E) (f : Plane → ℝ) : Prop :=
  ∃ (L : Pending q E) (a : ℕ), Ok T B ε L ∧ 0 < a ∧ Acts T B ε L u f a

theorem Plan.real {x f} (h : Plan T B ε (C x) f) (he : 0 ≤ ε) : Deliver T B ε x f := by
  obtain ⟨L,a,ok,ha,p⟩ := h
  intro δ hδ I W hW
  have hη : 0 < δ / a := by positivity
  obtain ⟨_,V,e,hv,hfill⟩ := ok.fill hη hW
  obtain ⟨φ,hφ⟩ := prepare he hfill
  obtain ⟨_,U,g,hg,hr⟩ := p _ hη φ (hW.future hv) hφ
  refine ⟨_,U,_,hv.trans hg,?_⟩
  rwa [hφ.constant, Signal.rename_C, mul_div_cancel₀ _ (by positivity : (a:ℝ) ≠ 0)] at hr

theorem Plan.both {u v f g} (ha : Plan T B ε u f) (hb : Plan T B ε v g) :
    ∃ L, ∃ a : ℕ, Ok T B ε L ∧ 0 < a ∧
    ∀ η > 0, ∀ {I : Type} {W : Bose (ZMod q) E I} (φ : Eval q E I),
      Based T B W ε → Ready W ε η L φ →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ Reach V (Signal.rename e (φ u)) f (a*η) ∧
        Reach V (Signal.rename e (φ v)) g (a*η) := by
  obtain ⟨L,a,ok,ha,A⟩ := ha
  obtain ⟨R,b,hR,hb,B'⟩ := hb
  refine ⟨L ++ R,max a b,fun s i h => (List.mem_append.mp h).elim (ok s i) (hR s i),
    by omega, ?_⟩
  intro η hη I W φ hW h
  have l : Ready W ε η L φ :=
    ⟨h.constant,h.basic,fun s n hs => h.filled s n (List.mem_append_left _ hs)⟩
  have r : Ready W ε η R φ :=
    ⟨h.constant,h.basic,fun s n hs => h.filled s n (List.mem_append_right _ hs)⟩
  obtain ⟨_,V,e,he,x⟩ := A _ hη φ hW l
  obtain ⟨_,U,d,hd,y⟩ := B' _ hη _ (hW.future he) (r.future he)
  refine ⟨_,U,_,he.trans hd,?_,?_⟩
  · rw [← Signal.rename_rename]
    exact (x.rename hd.embeds).relax (by gcongr; omega)
  · rw [← Signal.rename_rename]
    exact y.relax (by gcongr; omega)

/-- Replay the derivation at the target lowered by nε. Compatibility with
products follows from (n+m)ε=nε+mε. -/
theorem along [Finite E] [Fact q.Prime] {n u f} (h : Rule T B n u f) (he : 0 ≤ ε) :
    Plan T B ε u (lower ε n f) := by
  induction h with
  | request a =>
    refine ⟨[],1,by simp [Ok],by decide,?_⟩
    intro η hη I W φ hW ready
    refine ⟨_,W,_,.refl _,?_⟩
    rw [ready.constant, Signal.rename_C]
    rcases hW.reach _ a with h | ⟨v,hv,h⟩
    · exact .inl h
    refine .genuine hv (by positivity) fun P => ?_
    have b := (le_max_left ..).trans (h P)
    simp only [lower,Nat.cast_one,one_mul]
    linarith only [b,hη]
  | holds a =>
    refine ⟨[],1,by simp [Ok],by decide,?_⟩
    intro η hη I W φ hW r
    refine ⟨_,W,_,.refl _,?_⟩
    rw [r.constant, Signal.rename_C]
    refine .genuine (.tap (.holds (a.mono hW.label))) (by positivity) fun P => ?_
    simpa [lower] using hη.le
  | zero f =>
    refine ⟨[],1,by simp [Ok],by decide,?_⟩
    intro η hη I W φ hw r
    exact ⟨_,W,_,.refl _,by rw [map_zero,map_zero]; exact Reach.zero⟩
  | base x =>
    refine ⟨[],1,by simp [Ok],by decide,?_⟩
    intro η hη I W φ hw r
    refine ⟨_,W,_,.refl _,?_⟩
    rw [r.constant, Signal.rename_C]
    exact .genuine (.tap (.center x)) (by positivity) (by simp [lower,hη.le,Pair.pl_zero])
  | indet s =>
    refine ⟨[],1,by simp [Ok],by decide,?_⟩
    intro η hη I W φ hw r
    refine ⟨_,W,_,.refl _,?_⟩
    simpa [show lower ε 0 0 = 0 from by funext; simp [lower]] using
      (r.basic s).rename (Future.refl W).embeds
  | mono _ b a =>
    obtain ⟨L,k,ok,hk,h⟩ := a
    refine ⟨L,k,ok,hk,?_⟩
    intro η hη I W φ hw r
    obtain ⟨J,V,e,hv,y⟩ := h η hη φ hw r
    exact ⟨_,V,e,hv,y.lower (fun P => (sub_le_sub_right (b P) _).trans (le_max_left ..))⟩
  | sup _ _ a b =>
    obtain ⟨L,k,ok,hk,h⟩ := a.both b
    refine ⟨L,k,ok,hk,?_⟩
    intro η hη I W φ hw r
    obtain ⟨J,V,e,hv,y,z⟩ := h η hη φ hw r
    refine ⟨_,V,e,hv,(y.sup z).lower fun P => le_max_of_le_left ?_⟩
    change _ ≤ max _ _
    dsimp [lower]
    rw [← max_sub_sub_right]
    gcongr <;> omega
  | add _ _ a b =>
    obtain ⟨L,k,ok,hk,h⟩ := a.both b
    refine ⟨L,k,ok,hk,?_⟩
    intro η hη I W φ hw r
    obtain ⟨J,V,e,hv,y,z⟩ := h η hη φ hw r
    refine ⟨_,V,e,hv,?_⟩
    rw [map_add,map_add]
    refine Reach.add_same (y.lower fun P => le_max_of_le_left ?_)
      (z.lower fun P => le_max_of_le_left ?_)
    · dsimp [lower]
      gcongr <;> first | exact min_le_left .. | omega
    · dsimp [lower]
      gcongr <;> first | exact min_le_right .. | omega
  | smul _ c a =>
    obtain ⟨L,k,ok,hk,h⟩ := a
    refine ⟨L,k,ok,hk,?_⟩
    intro η hη I W φ hw r
    obtain ⟨J,V,e,hv,y⟩ := h η hη φ hw r
    exact ⟨_,V,e,hv,by rw [map_smul,map_smul]; exact y.smul c⟩
  | @mul u v f g h n m _ _ c a b =>
    obtain ⟨L,k,ok,hk,A⟩ := a.both b
    refine ⟨L,3*k,ok,by positivity,?_⟩
    intro η hη I W φ hw r
    obtain ⟨J,V,e,hv,y,z⟩ := A η hη φ hw r
    have bound : (k:ℝ) * η < ((3*k:ℕ):ℝ) * η / 2 := by
      push_cast
      linarith only [show 0 < (k:ℝ)*η by positivity]
    have shift (P Q) : lower ε (n+m) h (P+Q) ≤ lower ε n f P + lower ε m g Q := by
      dsimp [lower]
      rw [Nat.cast_add,add_mul]
      linarith only [c P Q]
    obtain ⟨K,U,d,hd,p⟩ := y.mul z bound shift
    refine ⟨_,U,_,hv.trans hd,?_⟩
    rw [← Signal.rename_rename,map_mul,map_mul]
    exact p
  | pow _ i a =>
    obtain ⟨L,k,ok,hk,h⟩ := a
    have hq := (Fact.out : q.Prime).pos
    refine ⟨L,q^i*k,ok,by positivity,?_⟩
    intro η hη I W φ hw r
    obtain ⟨J,V,e,hv,y⟩ := h η hη φ hw r
    refine ⟨_,V,e,hv,?_⟩
    rw [map_pow,map_pow]
    delta lower
    simpa only [lower,Nat.cast_mul,Nat.cast_pow,mul_sub,mul_assoc] using y.frob q i
  | @left s n _ a =>
    refine ⟨[(s,n)],1,?_,by decide,?_⟩
    · simp only [Ok,List.mem_singleton, Prod.mk.injEq]
      rintro t i ⟨rfl,rfl⟩
      exact a.real he
    intro η hη I W φ hw r
    refine ⟨_,W,_,.refl _,?_⟩
    rw [Nat.cast_one,one_mul]
    have h := (r.filled s n (by simp)).1.rename (Future.refl W).embeds
    exact h.lower (fun P => le_max_of_le_left (by dsimp [lower]; linarith only))
  | @right s n _ a =>
    refine ⟨[(s,n)],1,?_,by decide,?_⟩
    · simp only [Ok,List.mem_singleton, Prod.mk.injEq]
      rintro t i ⟨rfl,rfl⟩
      exact a.real he
    intro η hη I W φ hw r
    refine ⟨_,W,_,.refl _,?_⟩
    rw [Nat.cast_one,one_mul,map_sub,r.constant]
    have h := (r.filled s n (by simp)).2.rename (Future.refl W).embeds
    exact h.lower (fun P => le_max_of_le_left (by dsimp [lower]; linarith only))

theorem weighted [Fact q.Prime] [Finite E] {x f n}
    (h : Rule T B n (C x) f) (he : 0 ≤ ε) (hd : n * ε < δ)
    {I : Type} (W : Bose (ZMod q) E I) (hW : Based T B W ε) :
    ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
      Future W V e ∧ Reach V (Signal.C x) f δ := by
  obtain ⟨J,V,e,he',hy⟩ := (along h he).real he _ (sub_pos.mpr hd) W hW
  refine ⟨J,V,e,he',?_⟩
  rcases hy with h | ⟨v,hv,b⟩
  · exact .inl h
  refine .genuine hv ((by positivity : 0 ≤ (n:ℝ)*ε).trans hd.le) (fun P => ?_)
  have hb := (le_max_left ..).trans (b P)
  simp only [lower] at hb
  linarith only [hb]

end Replay
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
