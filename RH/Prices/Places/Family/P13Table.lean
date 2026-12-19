module
public import RH.Prices.Places.Family.P13Rates

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting

def LocalTest.map {A B : Type*} (f : A → B) : LocalTest A → LocalTest B
  | .one x => .one (f x)
  | .bounds x k => .bounds (f x) k
  | .product x y z => .product (f x) (f y) (f z)
  | .scalar x y k => .scalar (f x) (f y) k
  | .kernel x y => .kernel (f x) (f y)
  | .binary x y z a => .binary (f x) (f y) (f z) (f a)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting
end
