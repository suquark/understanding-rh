module
public import RH.Coefficients.Net.NetWay
public import RH.Coefficients.Net.LabelMask
import Mathlib.Tactic.Linarith
open OAI.NumberTheory.Transcendence.Tensor
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
variable {R L X Y Z : Type} [CommRing R]

inductive Soft (T : Bose R L X) : Signal R L X → PL → Prop
  | read {x f} : T.Read x f → Soft T x f
  | add {x y f g} : Soft T x f → Soft T y g → Soft T (x+y) (f ⊓ g)
  | sup {x f g} : Soft T x f → Soft T x g → Soft T x (f ⊔ g)
  | mono {x f g} : Soft T x f → g ≤ f → Soft T x g
  | smul {x f} : Soft T x f → ∀ r : R, Soft T (r • x) f
  | mul {x y} {f g h : PL} : Soft T x f → Soft T y g →
        (∀ P Q : Plane, h (P+Q) ≤ f P + g Q) → Soft T (x*y) h

namespace Soft
variable {T : Bose R L X} {U : Bose R L Y} {e : X → Y}
variable {x y : Signal R L X} {f g : PL}

theorem rename (hx : Soft T x f) (he : T.Embeds U e) :
    Soft U (Signal.rename e x) f := by
  induction hx with
  | read r => exact .read (he.read r)
  | add _ _ a b => rw [map_add]; exact .add a b
  | sup _ _ a b => exact .sup a b
  | mono _ h a => exact .mono a h
  | smul _ r a => rw [map_smul]; exact .smul a r
  | mul _ _ h a b => rw [map_mul]; exact .mul a b h

theorem neg (hx : Soft T x f) : Soft T (-x) f := by simpa using hx.smul (-1)
theorem sub (hx : Soft T x f) (hy : Soft T y g) :
    Soft T (x-y) (f ⊓ g) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem lower (hx : Soft T x f) {δ : ℝ} (hd : 0 ≤ δ) :
    Soft T x (f - PL.const δ) := hx.mono fun _ => sub_le_self _ hd

private theorem pieces {δ : ℝ} (hx : T.Read x (f - PL.const (δ/8))) (hd : 0 < δ) :
    ∃ (Y : Type) (V : Bose R L Y) (i : X → Y), Way T V i ∧
      ∃ (ι : Type) (_ : Fintype ι) (z : ι → Signal R L Y) (q : ι → PL),
        ∑ j, z j = Signal.rename i x ∧
        (∀ j, V.Tapped (z j) (q j)) ∧ ∀ j P, f P - δ / 2 ≤ q j P := by
  obtain ⟨D⟩ := Mask.Label.make (fun _ : Unit => f) (show 0 < δ/8 by linarith)
  have h (P : Plane) : D.M.profile P < (f - PL.const (δ/8)) P :=
    (D.high P).trans_le (sub_le_sub (finInf_le (fun _ : Unit => f) () P) le_rfl)
  refine ⟨_,_,_,Way.mask D.M hx h,_,_,_,_,D.sum_part x,D.tapped T x,?_⟩
  intro j P
  have k : f P - 4*(δ/8) ≤ D.M.clause j P := D.low j P
  linarith only [k]

private theorem product {δ : ℝ} {h : PL}
    (hx : T.Read x (f - PL.const (δ/8))) (hy : T.Read y (g - PL.const (δ/8)))
    (hd : 0 < δ) (split : ∀ P Q, h (P+Q) ≤ f P + g Q) :
    ∃ (Y : Type) (U : Bose R L Y) (i : X → Y), Way T U i ∧
      U.Read (Signal.rename i (x*y)) (h - PL.const δ) := by
  obtain ⟨Y,V,i,hi,I,_,a,A,ea,ta,la⟩ := pieces hx hd
  obtain ⟨Z,U,j,hj,J,_,b,B,eb,tb,lb⟩ := pieces (hi.embeds.read hy) hd
  refine ⟨_,_,_,hi.trans hj,?_⟩
  rw [map_mul, ← Signal.rename_rename, ← ea, map_sum,
      ← Signal.rename_rename, ← eb, Finset.sum_mul]
  apply Read.sum
  intro s _
  rw [Finset.mul_sum]
  apply Read.sum
  intro t _
  have est (P Q : Plane) : h (P+Q) - δ ≤ A s P + B t Q := by
    linarith only [la s P,lb t Q,split P Q]
  have fin : (A s).FiniteConv (B t) := by
    refine ⟨h 0 - δ,fun P => ?_⟩
    simpa only [add_neg_cancel] using est P (-P)
  refine ((hj.embeds.tapped (ta s)).mul (tb t) fin).read.mono fun P => ?_
  obtain ⟨u,v,rfl,hv⟩ := fin.attain P
  rw [hv]
  exact est u v

def All (T : Bose R L X) (x : Signal R L X) (f : PL) : Prop :=
  ∀ {Y : Type} {U : Bose R L Y} {e : X → Y}, T.Embeds U e →
    Ready U (Signal.rename e x) f

private theorem both {δ : ℝ} (a : All T x f) (b : All T y g)
    (he : T.Embeds U e) (hd : 0 < δ) :
    ∃ (Z : Type) (V : Bose R L Z) (i : Y → Z), Way U V i ∧
      V.Read (Signal.rename i (Signal.rename e x)) (f - PL.const δ) ∧
      V.Read (Signal.rename i (Signal.rename e y)) (g - PL.const δ) := by
  obtain ⟨Z,V,h,d,ah⟩ := a he δ hd
  obtain ⟨_,W,j,k,bj⟩ := b (he.trans d.embeds) δ hd
  refine ⟨_,_,_,d.trans k,?_,?_⟩
  · simpa only [Signal.rename_rename,Function.comp_assoc] using k.embeds.read ah
  · simpa only [Signal.rename_rename,Function.comp_assoc] using bj

theorem strong (hx : Soft T x f) : All T x f := by
  induction hx with
  | read h =>
    intro Y U e he δ hd
    refine ⟨_,_,_,Way.refl U,?_⟩
    rw [Signal.rename_id]
    exact (he.read h).mono (fun _ => sub_le_self _ hd.le)
  | add _ _ a b =>
    intro Y U e he δ hd
    obtain ⟨Z,V,i,h,u,v⟩ := both a b he hd
    refine ⟨_,_,_,h,?_⟩
    rw [map_add,map_add]
    refine (u.add v).mono fun P => ?_
    simp [PL.inf_apply,PL.sub_apply,PL.const_apply,min_sub_sub_right]
  | sup _ _ a b =>
    intro Y U e he δ hd
    obtain ⟨Z,V,i,h,u,v⟩ := both a b he hd
    refine ⟨_,_,_,h,(u.sup v).mono fun P => ?_⟩
    simp [PL.sup_apply,PL.sub_apply,PL.const_apply,max_sub_sub_right]
  | mono _ h a =>
    intro Y U e he δ hd
    obtain ⟨Z,V,i,r,u⟩ := a he δ hd
    exact ⟨_,_,_,r,u.mono (fun P => sub_le_sub (h P) le_rfl)⟩
  | smul _ r a =>
    intro Y U e he δ hd
    obtain ⟨Z,V,i,k,u⟩ := a he δ hd
    refine ⟨_,_,_,k,?_⟩
    rw [map_smul,map_smul]
    exact u.smul r
  | mul _ _ h a b =>
    intro Y U e he δ hd
    obtain ⟨Z,V,i,k,u,v⟩ := both a b he (show 0 < δ/8 by linarith)
    obtain ⟨W,A,j,d,c⟩ := product u v hd h
    refine ⟨_,_,_,k.trans d,?_⟩
    simpa only [Signal.rename_rename, Function.comp_assoc, map_mul] using c

end Soft
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
