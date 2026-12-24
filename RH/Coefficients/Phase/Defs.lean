-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Net.NetSoft

/-! A tag is a finite derivation. Only the two-line congruences are
charged. A predicate on the list of available congruences lets the
price proof choose that list before selecting the scale or any sector. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X : Type} [CommRing R] {p : ℕ} {T : Bose R L X}

namespace Net
structure Seed (T : Bose R L X) (p : ℕ) where
  x : L → R
  u : Signal R L X
  v : Signal R L X
  A : Pair
  B : Pair
  hu : T.Taps u A
  hv : T.Taps v B
  eq : Signal.C x = u + v
  h : ∀ l, (p : R) ∣ x l ^ p - x l
  neg : A.b < 0
  pos : 0 < B.b

def Seed.profile (s : Seed T p) := (s.A.pl ⊓ s.B.pl).rescale (p : ℝ)

inductive Derivation (T : Bose R L X) (p : ℕ) (allow : Seed T p → Prop) :
    ℕ → Signal R L X → PL → Prop
  | read {n x f} (hx : Soft T x f) : Derivation T p allow n x f
  | two (s : Seed T p) (hs : allow s) : Derivation T p allow 1 (Signal.C s.x) s.profile
  | add {n x y f g} (hx : Derivation T p allow n x f) (hy : Derivation T p allow n y g) :
      Derivation T p allow n (x+y) (f ⊓ g)
  | sup {n x f g} (hx : Derivation T p allow n x f) (hy : Derivation T p allow n x g) :
      Derivation T p allow n x (f ⊔ g)
  | mono {n x f g} (hx : Derivation T p allow n x f) (h : g ≤ f) : Derivation T p allow n x g
  | smul {n x f} (hx : Derivation T p allow n x f) (r : R) : Derivation T p allow n (r • x) f
  | mul_profile {n x y} {f g h : PL} (hx : Derivation T p allow n x f) (hy : Net.Soft T y g)
      (split : ∀ P Q, h (P+Q) ≤ f P + g Q) : Derivation T p allow n (x*y) h
  | joint {a b x y} {f g w k h : PL}
      (hx : Derivation T p allow a x f) (hy : Derivation T p allow b y g)
      (wx : Soft T x w) (zy : Soft T y k)
      (left : ∀ P Q, h (P+Q) ≤ f P + k Q)
      (right : ∀ P Q, h (P+Q) ≤ w P + g Q) :
      Derivation T p allow (a+b) (x*y) h

end Net

def Tag (T : Bose R L X) (p n : ℕ) (x : Signal R L X) (f : PL) : Prop :=
  Net.Derivation T p (fun _ => True) n x f

namespace Tag
variable {n : ℕ} {x y : Signal R L X} {f g : PL} {c : ℝ}

lemma read (hx : T.Read x f) : Tag T p n x f := Net.Derivation.read (.read hx)
lemma ordinary (hx : Net.Soft T x f) : Tag T p n x f := Net.Derivation.read hx
lemma two {z : L → R} {u v : Signal R L X} {A B : Pair}
    (hu : T.Taps u A) (hv : T.Taps v B) (eq : Signal.C z = u + v)
    (h : ∀ l, (p : R) ∣ z l ^ p - z l) (neg : A.b < 0) (pos : 0 < B.b) :
    Tag T p 1 (Signal.C z) ((A.pl ⊓ B.pl).rescale (p : ℝ)) :=
  Net.Derivation.two ⟨z,u,v,A,B,hu,hv,eq,h,neg,pos⟩ True.intro

lemma add (hx : Tag T p n x f) (hy : Tag T p n y g) : Tag T p n (x+y) (f ⊓ g) :=
  Net.Derivation.add hx hy
lemma sup (hx : Tag T p n x f) (hy : Tag T p n x g) : Tag T p n x (f ⊔ g) :=
  Net.Derivation.sup hx hy
lemma mono (hx : Tag T p n x f) (h : g ≤ f) : Tag T p n x g := Net.Derivation.mono hx h
lemma smul (hx : Tag T p n x f) (r : R) : Tag T p n (r • x) f := Net.Derivation.smul hx r
lemma mul_profile {h : PL} (hx : Tag T p n x f) (hy : Net.Soft T y g)
    (split : ∀ P Q, h (P+Q) ≤ f P + g Q) : Tag T p n (x*y) h :=
  Net.Derivation.mul_profile hx hy split
lemma joint {a b : ℕ} {w k h : PL} (hx : Tag T p a x f) (hy : Tag T p b y g)
    (wx : Net.Soft T x w) (zy : Net.Soft T y k)
    (left : ∀ P Q, h (P+Q) ≤ f P + k Q)
    (right : ∀ P Q, h (P+Q) ≤ w P + g Q) : Tag T p (a+b) (x*y) h :=
  Net.Derivation.joint hx hy wx zy left right
end Tag
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
