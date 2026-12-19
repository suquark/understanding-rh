module
public import RH.Certificates.Moves.RawCode
public import Mathlib.Data.Fintype.EquivFin

/-! Decide the equality required by the pricing rules. An isomorphism
may rename coordinates, but must send the local partition at every
named site into the corresponding target partition. Outside the target
list the latter partition has only one class. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace Certified
open Watch

namespace RawCode
variable {K : Type} [Field K] (c d : RawCode)

def zero : Prop := ∀ i, c.coeff i = 0

def sends (f : Fin c.n → Fin d.n) : Prop :=
  (∀ x, c.coeff x = d.coeff (f x)) ∧
  ∀ i x y, c.sameAt (d.site i) x y → d.color i (f x) = d.color i (f y)

def isomorphic : Prop :=
  ∃ f : Fin c.n → Fin d.n, c.sends d f ∧
    (∀ x y, f x = f y → x = y) ∧ ∀ z, ∃ x, f x = z

instance zeroDec : Decidable c.zero := by unfold zero; infer_instance
/-- Build a relabelling one entry at a time. The predicate A checks one
entry against all earlier choices. B checks any two entries. -/
def matchEntries {m : ℕ} : (n : ℕ) → (Fin n → Fin m → Bool) →
    (Fin n → Fin m → Fin n → Fin m → Bool) → Bool
  | 0,_,_ => true
  | n+1,A,B => (List.finRange m).any fun y =>
      A 0 y && B 0 y 0 y && matchEntries n
        (fun i z => A i.succ z && B 0 y i.succ z && B i.succ z 0 y)
        (fun i z j t => B i.succ z j.succ t)

theorem matchEntries_iff {m : ℕ} (n : ℕ) (A : Fin n → Fin m → Bool)
    (B : Fin n → Fin m → Fin n → Fin m → Bool) :
    matchEntries n A B = true ↔
    ∃ f : Fin n → Fin m, (∀ i, A i (f i) = true) ∧ ∀ i j, B i (f i) j (f j) = true := by
  induction n with
  | zero =>
    exact iff_of_true rfl ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [matchEntries,List.any_eq_true]
    simp only [List.mem_finRange,true_and,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨y,⟨ay,byy⟩,g,ok,pair⟩
      refine ⟨Fin.cons y g, ?_, ?_⟩
      · exact Fin.cases ay fun k => (ok k).1.1
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact byy
        · exact (ok _).1.2
        · exact (ok _).2
        · exact pair _ _
    · rintro ⟨f,ok,pair⟩
      exact ⟨f 0,⟨ok _,pair _ _⟩,fun i => f i.succ,
        fun i => ⟨⟨ok _,pair _ _⟩,pair _ _⟩,fun i j => pair _ _⟩

def relabel : Bool :=
  decide (c.n = d.n) && matchEntries c.n
    (fun x y => decide (c.coeff x = d.coeff y))
    (fun x y z t => decide ((y = t → x = z) ∧
      ∀ i, c.sameAt (d.site i) x z → d.color i y = d.color i t))

theorem relabel_iff : c.relabel d = true ↔ c.isomorphic d := by
  simp only [relabel,Bool.and_eq_true,matchEntries_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨size,f,h,k⟩
    have inj : Function.Injective f := fun _ _ => (k _ _).1
    have bij := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj,by simpa only [Fintype.card_fin] using size⟩
    exact ⟨f,⟨h,fun _ x z => (k x z).2 _⟩,fun _ _ heq => inj heq,bij.2⟩
  · rintro ⟨f,⟨h,k⟩,hf,hg⟩
    have bij : Function.Bijective f := ⟨fun x z => hf x z,hg⟩
    exact ⟨by simpa only [Fintype.card_fin] using Fintype.card_of_bijective bij,
      f,h,fun x z => ⟨hf x z,fun _ => k _ _ _⟩⟩

instance isomorphicDec : Decidable (c.isomorphic d) :=
  decidable_of_iff (c.relabel d = true) (relabel_iff c d)

def equal := decide ((c.zero ∧ d.zero) ∨ c.isomorphic d)

theorem zero_iff (w : ℚ ≃+* K) : c.zero ↔ (c.raw w).val = 0 := by
  change (∀ i, c.coeff i = 0) ↔ c.tensor w = 0
  constructor
  · exact fun h => funext fun i => (congrArg w (h i)).trans (map_zero _)
  · exact fun h i => w.injective ((congrFun h i).trans (map_zero w).symm)

theorem sends_iff (w : ℚ ≃+* K) (f : Fin c.n → Fin d.n) :
    c.sends d f ↔ c.layout.Local d.layout f ∧ ∀ x, c.tensor w x = d.tensor w (f x) := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨?_,fun x => congrArg w (h x)⟩
    intro s x y p i hi
    subst s
    exact g i x y p
  · rintro ⟨g,h⟩
    exact ⟨fun x => w.injective (h x),fun i x y r => g (d.site i) r i rfl⟩

theorem isomorphic_iff (w : ℚ ≃+* K) : c.isomorphic d ↔ Raw.Iso (c.raw w) (d.raw w) := by
  classical
  constructor
  · rintro ⟨f,h,hf,s⟩
    let e := Equiv.ofBijective f ⟨fun _ _ => hf _ _,s⟩
    exact ⟨e,(c.sends_iff d w f).mp h⟩
  · rintro ⟨e,g,h⟩
    exact ⟨e,(c.sends_iff d w e).mpr ⟨g,h⟩,fun _ _ h => e.injective h,e.surjective⟩

theorem equal_iff (w : ℚ ≃+* K) : c.equal d = true ↔ c.obj w = d.obj w := by
  rw [equal,decide_eq_true_eq,zero_iff c w,zero_iff d w,isomorphic_iff c d w,
    obj,obj,Raw.obj_eq,Raw.Rel,or_comm]

end RawCode
end Certified
