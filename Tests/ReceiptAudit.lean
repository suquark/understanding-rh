import RH.Coefficients.FiniteCuts.Products.StripRead
import RH.Coefficients.Net.NetMiddle
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Tag
variable {R L X : Type} [CommRing R]
variable {T : Bose R L X} {p n : ℕ} {x y : Signal R L X} {f g : PL} {c : ℝ}

lemma mul_add {a b : ℕ}
    (hx : T.Tag p a x (.const c)) (hy : T.Tag p b y (.const c))
    (xt : T.Taps x 0) (yt : T.Taps y 0) :
    T.Tag p (a + b) (x * y) (.const c) := by
  have x0 : Net.Soft T x 0 := .read (by rw [← Pair.pl_zero]; exact .tap xt)
  have y0 : Net.Soft T y 0 := .read (by rw [← Pair.pl_zero]; exact .tap yt)
  exact hx.joint hy x0 y0 (fun _ _ => by simp) (fun _ _ => by simp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Tag

open OAI.NumberTheory.ExtendedRiemannHypothesis
#check Bose.Net.Derivation.joint
#check Bose.Tag.mul_add
#check Bose.Tag.mul_profile
#check Bose.Tag.joint
#check Bose.Embeds.tag
#print FiniteCuts.Halves
#print FiniteCuts.Tables.Ready
#print axioms Bose.Tag.mul_add
#print axioms Bose.Tag.mul_profile
#print axioms Bose.Tag.joint
#print axioms Bose.Embeds.tag
#print axioms Bose.Tag.lower
#print axioms Transfer.Cut.priced
#print axioms Bose.Tag.plain
#print axioms FiniteCuts.bisect
#print axioms FiniteCuts.Tables.supply
#print axioms FiniteCuts.Direct.step
#print axioms FiniteCuts.Direct.Test.product
#print axioms Bose.Net.Board.works
#print axioms Bose.Net.Board.price
#print axioms Bose.Net.middle
