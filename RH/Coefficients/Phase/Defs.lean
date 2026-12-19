module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Defs
public import RH.Coefficients.Phase.PhaseMaximum

/-!
# Tag certificates

As in ERH "Frobenius and the pressure of a product", certificates record how
much a signal can be lowered in local pressure comparisons. The tags are natural
numbers. The counting bound on a tag is not built into the certificate, only
needed at the pressure theorem (`n ≤ p`). A certificate at a high tag, even
above `p`, can be used at any smaller tag.

We implement only the product rules for **constant profiles**, as needed in
"From spectral cuts to finite certificates". The two-sided product rule has positivity constraints
including zero constant term for one of the input signals; these will simplify
the formal series substitutions in the comparison. In the application, that input
is a row variable.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Pressure.Exchange.SimpleMask LocalData

@[expose] public section

/-- This list of instructions ignores signal values, number fields and
temperatures. A binary sum is kept distinct from a maximum of two tests. -/
inductive Fee
  | free
  | plus (left right : Fee)
  | copies (m n : ℕ) (left right : Fee)
  | pair (c : ℝ) (anchor : Pair) (left right : Fee)

noncomputable def Fee.eval : Fee → ℝ → ℝ
  | .free => 0
  | .plus u v => fun d => u.eval d + v.eval d
  | .copies m n u v => fun d => m * u.eval (d/2) + n * v.eval (d/2)
  | .pair c C u v => pairFee c C u.eval v.eval

namespace Bose
variable {R L X : Type} [CommRing R]

inductive Receipt (T : Bose R L X) (p : ℕ) : ℕ → Signal R L X → PL → Fee → Prop
  | bottom {x f} : Receipt T p 0 x f .free
  | read {n x f} (hx : T.Read x f) : Receipt T p n x f .free
  | dvd {n x f} (h : (p : Signal R L X) ∣ x) : Receipt T p n x f .free
  | frob {x z} {f g : PL} (hz : T.Read z g) (h : (p : Signal R L X) ∣ x ^ p - z)
      (hfg : ∀ P, p * f P ≤ g (p • P)) : Receipt T p 1 x f .free
  | add {n x y f g A B} (hx : Receipt T p n x f A) (hy : Receipt T p n y g B) :
      Receipt T p n (x+y) (f ⊓ g) (.plus A B)
  | sup {n x f g A B} (hf : Receipt T p n x f A) (hg : Receipt T p n x g B)
      {s t : Rows} (hs : s.Holds f) (ht : t.Holds g) :
      Receipt T p n x (f ⊔ g) (.copies (Fintype.card s.I) (Fintype.card t.I) A B)
  | mono {n x f g A} (hx : Receipt T p n x f A) (h : g ≤ f) : Receipt T p n x g A
  | smul {n x f A} (hx : Receipt T p n x f A) (r : R) : Receipt T p n (r • x) f A
  | mul {n x y c A} (hx : Receipt T p n x (.const c) A) (hy : T.Taps y 0) :
      Receipt T p n (x*y) (.const c) A
  | mul_add {a b x y c A B} {u : Pair}
      (hx : Receipt T p a x (.const c) A) (hy : Receipt T p b y (.const c) B)
      (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c)
      (hx0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
      (hu : T.Taps x u) (huc : c ≤ u.b) :
      Receipt T p (a + b) (x * y) (.const c) (.pair c u A B)

/-- Asking whether a signal has tag n leaves its fee unspecified.
The proof records one fee for the whole argument. -/
def Tag (T : Bose R L X) (p n : ℕ) (x : Signal R L X) (f : PL) : Prop :=
  ∃ A, T.Receipt p n x f A

namespace Tag

variable {T : Bose R L X} {p n : ℕ} {x y : Signal R L X} {f g : PL} {c : ℝ}

lemma bottom : T.Tag p 0 x f := ⟨_,.bottom⟩
lemma read (hx : T.Read x f) : T.Tag p n x f := ⟨_,.read hx⟩
lemma dvd (hx : (p : Signal R L X) ∣ x) : T.Tag p n x f := ⟨_,.dvd hx⟩
lemma frob {z : Signal R L X} (hz : T.Read z g) (h : (p : Signal R L X) ∣ x ^ p - z)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : T.Tag p 1 x f := ⟨_,.frob hz h hfg⟩

lemma add (hx : T.Tag p n x f) (hy : T.Tag p n y g) : T.Tag p n (x+y) (f ⊓ g) := by
  obtain ⟨_,u⟩ := hx
  obtain ⟨_,v⟩ := hy
  exact ⟨_,.add u v⟩

lemma sup (hx : T.Tag p n x f) (hy : T.Tag p n x g) : T.Tag p n x (f ⊔ g) := by
  obtain ⟨_,u⟩ := hx
  obtain ⟨_,v⟩ := hy
  obtain ⟨s,hs⟩ := tests f
  obtain ⟨t,ht⟩ := tests g
  exact ⟨_,.sup u v hs ht⟩

lemma mono (hx : T.Tag p n x f) (h : g ≤ f) : T.Tag p n x g :=
  hx.imp fun _ u => u.mono h

lemma smul (hx : T.Tag p n x f) (r : R) : T.Tag p n (r • x) f :=
  hx.imp fun _ u => u.smul r

lemma mul (hx : T.Tag p n x (.const c)) (hy : T.Taps y 0) : T.Tag p n (x*y) (.const c) :=
  hx.imp fun _ u => u.mul hy

lemma mul_add {a b : ℕ} {u : Pair}
    (hx : T.Tag p a x (.const c)) (hy : T.Tag p b y (.const c))
    (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c)
    (hx0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
    (hu : T.Taps x u) (huc : c ≤ u.b) :
    T.Tag p (a + b) (x * y) (.const c) := by
  obtain ⟨_,s⟩ := hx
  obtain ⟨_,t⟩ := hy
  exact ⟨_,.mul_add s t xt yt hc hx0 hu huc⟩

end Tag
end Bose
end
end OAI.NumberTheory.ExtendedRiemannHypothesis
